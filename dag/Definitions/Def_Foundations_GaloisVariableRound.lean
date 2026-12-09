import Definitions.Def_Foundations_GaloisVariableCounter
import Definitions.Def_Foundations_GaloisFreshStream

/-! Section 9.7. A real variable-IV encryption round first reads the reserved
hash key, derives J0, then reads its mask and its required payload counters.
A uniform primitive restricted to a fresh counter lane gives the exact
uniform response, including the partial final block and tag truncation. -/
set_option maxRecDepth 4096
namespace Foundations.GaloisVariableRound
open Cslib SigabaNeo Probability.PMF GaloisPolynomial GaloisConcreteField GaloisHashedIV
open GaloisPrefixBound GaloisBlockQueries GaloisLengths GaloisAdaptiveDomains GaloisFreshStream

abbrev Slot := Option Index
def position (x : Bits) : Slot → Bits
  | none => x
  | some i => GaloisVariableCounter.offset x (i.val+1)

theorem injective (x : Bits) : Function.Injective (position x) := by
  let f : Slot → ℕ := Option.elim' 0 (fun i : Index => i.val+1)
  have addr (i : Slot) : position x i=GaloisVariableCounter.offset x (f i) := by
    cases i <;> simp [f,position,Option.elim',GaloisVariableCounter.start]
  have small (i : Slot) : f i<2^32 := by
    cases i with
    | none => decide
    | some i => change i.val+1<2^32; have := i.isLt; omega
  intro a b e
  rw [addr,addr] at e
  have h := GaloisVariableCounter.unique _ _ _ (small a) (small b) e
  cases a with
  | none => cases b with
            | none => rfl
            | some b => exact False.elim (Nat.zero_ne_add_one _ h)
  | some a => cases b with
              | none => exact False.elim (Nat.zero_ne_add_one _ h.symm)
              | some b => exact congrArg some (Fin.ext (Nat.add_right_cancel h))

noncomputable def row (v : Slot → R) : GaloisFreshStream.Row := (fun i => v (some i),v none)
noncomputable def rowEquiv : (Slot → R) ≃ GaloisFreshStream.Row where
  toFun := row
  invFun r := fun i => i.elim r.2 r.1
  left_inv f := by funext i; cases i <;> rfl
  right_inv _ := rfl

noncomputable def answer (t u : ℕ) (hw : t+u=128) (h : R) (x : Bits) (p : Packet) (g : Bits → R) :=
  let z := GaloisFreshStream.answer h p (row (g ∘ position x))
  (z.1,tagPrefix t u hw z.2)

theorem fresh (t u : ℕ) (hw : t+u=128) (h : R) (x : Bits) (p : Packet) :
    (uniformOfFintype (Bits → R)).map (answer t u hw h x p) =
      (uniformAnswer p).map (fun z => (z.1,tagPrefix t u hw z.2)) := by
  have e := uniformOfFintype_map_comp (R:=R) (injective x)
  rw [← GaloisFreshStream.fresh h p,← uniformOfFintype_map_equiv rowEquiv,← e,PMF.map_comp,PMF.map_comp,PMF.map_comp]
  rfl

def indices (p : Packet) : List Slot :=
  none::List.ofFn (fun i : Fin ((p.val.ct.length+15)/16) => some (⟨i.val,lt_of_lt_of_le i.isLt p.property⟩ : Index))

noncomputable def readSlots (x : Bits) {α : Type} : List Slot → ((Slot → R) → α) → (Slot → R) → Pgm α
  | [], done, buf => .pure (done buf)
  | i::is, done, buf => .liftBind (position x i) fun z => readSlots x is done (Function.update buf i (bits.symm z))

theorem read_law {α : Type} (g : Bits → Bits) (x : Bits) (is : List Slot) (done : (Slot → R) → α) (buf : Slot → R) :
    eval g (readSlots x is done buf) = done (fun i => if i∈is then bits.symm (g (position x i)) else buf i) := by
  induction is generalizing buf with
  | nil => simp [readSlots,eval];rfl
  | cons a as ih =>
    rw [readSlots,eval,ih]
    apply congrArg done
    funext i
    by_cases e : i=a <;> by_cases hit : i∈as <;> simp_all [Function.update]

theorem read_cost {α : Type} (x : Bits) (is : List Slot) (done : (Slot → R) → α) (buf : Slot → R) :
    (readSlots x is done buf).IsQueryBounded is.length := by
  induction is generalizing buf with
  | nil => constructor
  | cons a as ih => exact .liftBind _ _ _ fun _ => ih _

theorem answer_on (h : R) (p : Packet) (f g : Slot → R) (on : ∀ i∈indices p, f i=g i) :
    GaloisFreshStream.answer h p (row f)=GaloisFreshStream.answer h p (row g) := by
  have hc : ciphertext p (row f).1=ciphertext p (row g).1 := by
    unfold ciphertext
    apply congrArg (pack p.val)
    apply congrArg (xorAt p.val.ct)
    funext i
    let j := GaloisFreshStream.offset p.val.ct.length p.property i
    have small : i.val/16<(p.val.ct.length+15)/16 := by have := i.isLt;omega
    have mem : some j.1∈indices p := by
      apply List.mem_cons_of_mem
      exact List.mem_ofFn.mpr ⟨⟨_,small⟩,rfl⟩
    exact congrArg (fun v : R => GaloisConcreteEncoding.block.symm v j.2) (on _ mem)
  simp only [GaloisFreshStream.answer,hc]
  rw [show (row f).2=(row g).2 from on none (by simp [indices])]

noncomputable def operation (t u : ℕ) (hw : t+u=128) (v : NonceBytes) (p : Packet) : Pgm (Input × BitString t) :=
  .liftBind (fun _ => false) fun key =>
    let h := bits.symm key
    readSlots (initial h v) (indices p) (fun f =>
      let z := GaloisFreshStream.answer h p (row f)
      (z.1,tagPrefix t u hw z.2)) (fun _ => 0)

theorem round (t u : ℕ) (hw : t+u=128) (v : NonceBytes) (p : Packet) (g : Bits → Bits) :
    let h := bits.symm (g (fun _ => false))
    (operation t u hw v p).IsQueryBounded ((p.val.ct.length+15)/16+2) ∧
      eval g (operation t u hw v p)=answer t u hw h (initial h v) p (bits.symm ∘ g) := by
  intro h
  constructor
  · apply OracleComp.IsCostBounded.liftBind
    intro key
    let fn := fun f => let z := GaloisFreshStream.answer (bits.symm key) p (row f); (z.1,tagPrefix t u hw z.2)
    change (readSlots (initial (bits.symm key) v) (indices p) fn (fun _ => 0)).IsQueryBounded _
    have len : (indices p).length=(p.val.ct.length+15)/16+1 := by simp [indices]
    exact len ▸ read_cost _ _ _ _
  · simp only [operation,eval,read_law,answer]
    have eq := answer_on h p (fun i => if i∈indices p then bits.symm (g (position (initial h v) i)) else 0)
      (bits.symm ∘ g ∘ position (initial h v)) (fun i hi => by simp [hi])
    exact congrArg (fun z : Input × R => (z.1,tagPrefix t u hw z.2)) eq

end Foundations.GaloisVariableRound
