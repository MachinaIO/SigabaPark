import Definitions.Def_Foundations_ThresholdRSASplitSample

/-! Adaptive two-server RSA simulation with a single signed corrupted key,
an arbitrary symmetric body machine and an independently stateful ordinary
left/right port. Auxiliary messages occupy L bits with zero padding. -/
namespace Foundations.ThresholdRSASplitAdaptive
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open Cslib.Probability Cslib.Probability.PMF RSAHashStages RSAHashWires ShamirRoot
open ThresholdRSASplitPayload ThresholdRSASplitSample
open scoped ENNReal
variable {n : ℕ} [NeZero n]

def pad : ℕ → Word → Word
  | 0,_ => []
  | L+1,x => hd x::pad L x.tail
@[simp] theorem pad_length (L : ℕ) (x : Word) : (pad L x).length=L := by induction L generalizing x <;> simp [pad, *]
def padP : ℕ → Prog 9
  | 0 => .nop 1
  | L+1 => .ifBit 0 (.prim (.snoc 1 true)) (.prim (.snoc 1 false)) ⨾ .prim (.tail 0) ⨾ padP L
noncomputable def padM (L : ℕ) := (XProg.prog (padP L)).toMachineB 0 1 L

theorem padLaw (L : ℕ) (x : Word) : (padM L).run x=PMF.pure (pad L x) := by
  have wf : ∀ k,(padP k).WF := by intro k;induction k with
    | zero => trivial
    | succ k ih => exact ⟨⟨trivial,trivial⟩,trivial,ih⟩
  have cf : ∀ k,(padP k).CoinFree := by intro k;induction k with
    | zero => rfl
    | succ k ih => simp [padP,Prog.CoinFree,Prog.coinFreeB] at ih ⊢;exact ih
  have ev (k : ℕ) (s : Store 9) : run (padP k) s 1=s 1++pad k (s 0) := by
    induction k generalizing s with
    | zero => simp [padP,pad,run_nop]
    | succ k ih =>
      simp (config:={decide:=true}) [padP,pad,run_seq,run_ifBit,run_prim,Prim.apply,ih]
      split <;> simp_all
  have take (k l : ℕ) (hl : k≤l) (y : Word) : pad k (y.take l)=pad k y := by
    induction k generalizing l y with
    | zero => rfl
    | succ k ih =>
      cases l with
      | zero => omega
      | succ l => cases y with
        | nil => rfl
        | cons v ys => simpa [pad] using ih l (Nat.le_of_succ_le_succ hl) ys
  rw [padM,XProg.run_toMachineB (.prog (padP L)) (wf L),
    XProg.law_eq_run_flat_cf (.prog (padP L)) (cf L),PMF.pure_map]
  change PMF.pure (run (padP L) (inputStore 0 (x.take (L+1))) 1)=_
  rw [ev]
  simp [inputStore,take L (L+1) (by omega)]

def keyFields (e : ℕ) (z : ℤ) := [[decide (z<0)],toBits e z.natAbs]
def design (L e : ℕ) (z : ℤ) := (encodeTuple (keyFields e z)).map Sum.inl ++ frame Sum.inl ((List.range L).map Sum.inr)
noncomputable def localM (rp : RSA.Params) (n b e L : ℕ) [NeZero n] (i : Fin 2) (z : ℤ) (F : Machine) :=
  (padM L).andThenLin ((RSAHashWires.machine L (design L e z)).andThenLin (service rp n b e L i F).M)
def mask (d : ℕ) (i : Fin 2) (z : ℤ) := if i=0 then z else z+d
theorem known (d : ℕ) (i : Fin 2) (z : ℤ) : ThresholdRSATwoFull.key d (mask d i z) i=z := by
  fin_cases i <;> simp [mask,ThresholdRSATwoFull.key]

theorem localLaw (rp : RSA.Params) (b d e L : ℕ) (i : Fin 2) (z : ℤ) (m : Word) (F : Machine)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : z.natAbs<2^e) (key : ∀ y : ZMod n,(y^rp.e)^d=y) :
    CloseTo ((localM rp n b e L i z F).run m)
      ((uniformOfFintype (Fin 1 → ZMod n)).bind (fun v => answer rp d (mask d i z) (pad L m) F (v 0))) ((n:ℝ≥0∞)/2^b) := by
  let x := pad L m
  have lx : x.length=L := pad_length ..
  have ports : (design L e z).map (RSAHashWires.read x)=encodeTuple (input e z x) := by
    have indices : (List.range L).map (fun j => hd (x.drop j))=x := by
      apply List.ext_getElem <;> simp [lx]
      intro j hj
      have hh : j<x.length := by omega
      simp [hd,List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hh]
    have fr (a : List Wire) : (frame Sum.inl a).map (RSAHashWires.read x)=MultiTapeTM.frame (a.map (RSAHashWires.read x)) := by
      simp [frame,MultiTapeTM.frame,List.map_flatMap,List.flatMap_map,RSAHashWires.read,Function.comp_def]
    simp [design,keyFields,input,fr,List.map_map,Function.comp_def,RSAHashWires.read,indices,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [localM,Machine.run_andThenLin,padLaw,PMF.pure_bind,Machine.run_andThenLin,RSAHashWires.run_machine L _ x lx.le,ports,PMF.pure_bind]
  simpa [known] using uniform_residue rp b d e L i (mask d i z) x F hw hn he lx (by simpa [known] using hk) key

noncomputable def attacker (A : Machine 2) (R : ℕ) (rp : RSA.Params) (n b e L : ℕ) [NeZero n] (i : Fin 2) (z : ℤ) (F : Machine) :=
  ThresholdRSAForward.reduction A A.time R (localM rp n b e L i z F)
noncomputable def host {σ : Type} (O : Fin 1 × Word → StateT σ PMF Word) (rp : RSA.Params) (d L : ℕ)
    (i : Fin 2) (z : ℤ) (F : Machine) (q : Fin 2 × Word) (s : σ) :=
  if q.1=0 then O (0,q.2) s else
    (((uniformOfFintype (Fin 1 → ZMod n)).bind (fun v => answer rp d (mask d i z) (pad L q.2) F (v 0))).map (·,s))

theorem adaptive {σ : Type} (A : Machine 2) (R : ℕ) (rp : RSA.Params) (b d e L : ℕ) (i : Fin 2) (z : ℤ) (F : Machine)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : z.natAbs<2^e) (key : ∀ y : ZMod n,(y^rp.e)^d=y)
    (O : Fin 1 × Word → StateT σ PMF Word) (hR : ∀ w s,∀ y∈(O (0,w) s).support,y.1.length≤R) (w : Word) (s : σ) :
    CloseTo ((attacker A R rp n b e L i z F).runWith O w s)
      (A.runWith (host (n:=n) O rp d L i z F) w s) (A.time*((n:ℝ≥0∞)/2^b)) := by
  rw [attacker,ThresholdRSAForward.run _ _ _ _ le_rfl _ hR]
  apply ThresholdAdaptivePrecision.run
  intro q s
  by_cases hp : q.1=0
  · simpa [host,NonceTerminalMachine.host,hp] using (CloseTo.refl (O (0,q.2) s)).mono (by positivity : 0≤((n:ℝ≥0∞)/2^b))
  · simpa [host,NonceTerminalMachine.host,hp] using (localLaw rp b d e L i z q.2 F hw hn he hk key).map (·,s)
end Foundations.ThresholdRSASplitAdaptive
