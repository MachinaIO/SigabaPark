import Definitions.Def_Foundations_IDRequestRoute
/-! # Native output decoding for the extractor and local verifier
Both output arities use the implementation interface's malformed-word fallback. -/
namespace Foundations.IDNativeOutput
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM
open IDHostCircuit MerkleBounds GlueP GGMHM
def raw : Input ℕ id where
  D := fun n => {w : W // w.length ≤ n}
  word := fun _ x => x.val
  cap := id
  fits := fun _ w => w.property
  poly := linear (by simp)
noncomputable def out (two : Bool) (j : ℕ) : Wire raw :=
  let u := root raw
  let args := if two then [u.atField 0,u.atField 1] else [u.atField 0]
  IDMarkedDispatch.choose u (tupleW args) (u.atField j) (literal raw [])
def count (two : Bool) := if two then 2 else 1
theorem value (two : Bool) (j n : ℕ) (w : W) (len : w.length≤n) :
    (out two j).value n ⟨w,len⟩=(decodeTuple (count two) w).getD j [] := by
  let args := if two then [nth 0 w,nth 1 w] else [nth 0 w]
  have lhs : (out two j).value n ⟨w,len⟩=if w=encodeTuple args then nth j w else [] := by
    let x : raw.D n := ⟨w,len⟩
    have H (us : List (Wire raw)) := tuple_value us n x
    have E (k : ℕ) : ((root raw).atField k).value n x=nth k w := value_at ..
    cases two <;> change (if w=(tupleW _).value n x then ((root raw).atField j).value n x else [])=_ <;> simp only [Bool.false_eq_true,ite_false,ite_true,H,List.map_cons,List.map_nil,E] <;> rfl
  rw [lhs]
  by_cases h : ∃ l : List W,l.length=count two ∧ encodeTuple l=w
  · obtain ⟨l,hl,hw⟩ := h
    have eq : args=l := by
      cases two with
      | false =>
        obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp hl
        simp [args,←hw,nth_tuple,List.getD]
      | true =>
        obtain ⟨u,v,rfl⟩ := List.length_eq_two.mp hl
        simp [args,←hw,nth_tuple,List.getD]
    rw [if_pos (eq ▸ hw.symm),←hw,←hl,decodeTuple_encodeTuple,nth_tuple]
  · have no : ¬w=encodeTuple args := fun eq => h ⟨args,by cases two <;> rfl,eq.symm⟩
    simp [no,decodeTuple,h,List.getD]
noncomputable def machine (M : Machine) (two : Bool) (j : ℕ) :=
  M.andThenLin ((out two j).gate M.time).M
theorem execution (M : Machine) (two : Bool) (j : ℕ) (w : W) :
    (machine M two j).run w=(M.run w).map (fun a => (decodeTuple (count two) a).getD j []) := by
  rw [machine,Machine.run_andThenLin,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro s hs
  have len := MLoop.length_le_time_of_mem_run M w s hs
  exact ((out two j).run M.time ⟨s,len⟩).trans (congrArg PMF.pure (value two j M.time s len))
theorem uniform (two : Bool) (j : ℕ) : ∃ K d : ℕ,∀ M : Machine,(machine M two j).cost≤K*(M.cost+1)^d := by
  obtain ⟨k,d,H⟩ := (out two j).cost
  have hc : Poly (fun M : Machine => M.cost) Machine.cost := linear (by simp)
  have b : Poly (fun M : Machine => M.cost) (fun M => ((out two j).gate M.time).M.cost) :=
    ⟨k,d,fun M => (((out two j).gate M.time).cost.trans (H M.time)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change M.time+1 ≤ M.time+M.descLen+1;omega) d))⟩
  exact (((const 500000).mul hc).mul b).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
end Foundations.IDNativeOutput
