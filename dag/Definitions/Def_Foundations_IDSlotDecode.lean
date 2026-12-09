import Definitions.Def_Foundations_IDMarkedDispatch
/-! # Total bounded decoder for native verifier slot requests -/
namespace Foundations.IDSlotDecode
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM
open GGMHM GlueP ElGamalM MerkleBounds IDHostCircuit
def scan : ℕ → Prog 42
  | 0 => .prim (.clear 41)
  | r+1 => .ifBlank 0 (putW 41 [true]) (.ifBit 0 (.prim (.tail 0) ⨾ scan r) (.prim (.clear 41)))
abbrev valid (r : ℕ) (w : W) := w=unary w.length ∧ w.length<r
theorem shape : ∀ r,(scan r).LoopFree ∧ (scan r).CoinFree
  | 0 => ⟨trivial,rfl⟩
  | r+1 => ⟨⟨loopFree_putW ..,⟨trivial,(shape r).1⟩,trivial⟩,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(shape r).2⟩,rfl⟩⟩⟩
theorem eval (r : ℕ) (s : Store 42) : run (scan r) s 41=(if valid r (s 0) then [true] else []) := by
  induction r generalizing s with
  | zero => simp [scan,valid,run_prim,Prim.apply]
  | succ r ih =>
    cases e : s 0 with
    | nil => simp [scan,run_ifBlank,e,run_putW,valid,unary]
    | cons b w =>
      cases b <;> simp [scan,run_ifBlank,run_ifBit,e,hd,run_seq,run_prim,Prim.apply,ih,valid,unary,List.replicate_succ]
theorem count (r : ℕ) : (scan r).pcount≤8*r+1 := by
  induction r with
  | zero => simp [scan,pcount]
  | succ r ih => simp [scan,pcount,pcount_putW];omega
noncomputable def index {I : Type} {z : I → ℕ} {a : Input I z} (r : I → ℕ) (hr : Poly z r) (u : Wire a) : Wire a :=
  u.feed (fun i => ⟨pM (scan (r i)) (u.gate i).bound,_,cost_pM_le _ (shape _).1 _⟩)
    (fun i x => if valid (r i) (u.value i x) then [true] else []) (by
      intro i x;rw [run_pM_law _ (shape _).1 _ _ (u.fits i x),law_eq_run_of_coinFree _ (shape _).2,PMF.pure_map]
      simp [eval,inputStore]) (by
        have hc := (((const 8).mul hr).add (const 1)).of_le (fun i => count (r i))
        exact (const KM).mul (((u.cost.add hc).add (const 1)).pow 2))
noncomputable def decode {I : Type} {z : I → ℕ} {a : Input I z} (r : I → ℕ) (hr : Poly z r) (x : Wire a) :=
  let candidate := tupleW [x.atField 0,x.atField 1]
  let bounded := index r hr (x.atField 0)
  let reject := literal a []
  IDMarkedDispatch.choose x candidate (IDMarkedDispatch.choose bounded (literal a [true]) x reject) reject
theorem meaning {r : ℕ} (w : W) : (∃ q,IDRepeatedHost.readSlot (r:=r) w=some q) ↔
    w=encodeTuple [nth 0 w,nth 1 w] ∧ valid r (nth 0 w) := by
  constructor
  · rintro ⟨⟨j,m⟩,h⟩
    rw [(IDMarkedDispatch.read_iff ..).mp h]
    simp [nth_tuple,List.getD,valid,unary,j.isLt]
  · rintro ⟨can,ind,lt⟩
    refine ⟨(⟨(nth 0 w).length,lt⟩,nth 1 w),(IDMarkedDispatch.read_iff ..).mpr ?_⟩
    exact can.trans (congrArg (fun t => encodeTuple [t,nth 1 w]) ind)
theorem execution {I : Type} {z : I → ℕ} {a : Input I z} (r : I → ℕ) (hr : Poly z r) (x : Wire a) (i : I) (s : a.D i) :
    ((decode r hr x).gate i).M.run (a.word i s)=PMF.pure
      (if (IDRepeatedHost.readSlot (r:=r i) (x.value i s)).isSome then x.value i s else []) := by
  rw [(decode r hr x).run]
  change PMF.pure (if _ then (if _ then _ else _) else _)=_
  simp only [tuple_value,List.map_cons,List.map_nil,value_at]
  have eq := meaning (r:=r i) (x.value i s)
  let w := x.value i s
  change PMF.pure (if w=encodeTuple [nth 0 w,nth 1 w] then
    (if (if valid (r i) (nth 0 w) then [true] else [])=[true] then w else []) else [])=_
  change _=PMF.pure (if (IDRepeatedHost.readSlot (r:=r i) w).isSome then w else [])
  simp only [Option.isSome_iff_exists,meaning]
  by_cases h : w=encodeTuple [nth 0 w,nth 1 w]
  · rw [if_pos h]
    by_cases b : valid (r i) (nth 0 w)
    · rw [if_pos b,if_pos (And.intro h b)];rfl
    · rw [if_neg b,if_neg (by decide : ¬ ([] : W)=[true]),if_neg (fun H => b H.2)]
  · rw [if_neg h,if_neg (fun H => h H.1)]
end Foundations.IDSlotDecode
