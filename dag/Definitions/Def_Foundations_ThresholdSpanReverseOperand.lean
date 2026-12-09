import Definitions.Def_Foundations_ThresholdSpanDynamicPass
import Definitions.Def_Foundations_ThresholdSpanRestoreCost
/-! A runtime-selected coefficient is represented at slot zero of an extended
equation. The fixed-pivot restoration tape therefore serves every column. -/
namespace Foundations.ThresholdSpanReverseOperand
open SigabaNeo Cslib CurveField ThresholdSpanEliminate ThresholdSpanReverseStack
variable {q n : ℕ} [Fact q.Prime]
def coeff (r : Row (ZMod q) n) (p : Option (Fin n)) : Fin (n+1) → ZMod q :=
  Fin.cons (p.elim 1 r.1) fun i => if p=some i then 0 else r.1 i
def vec (x : Fin n → ZMod q) (p : Option (Fin n)) : Fin (n+1) → ZMod q :=
  Fin.cons (p.elim 0 x) x
def extract (p : Option (Fin n)) (z : Fin (n+1) → ZMod q) (i : Fin n) :=
  if p=some i then z 0 else z i.succ
theorem dot_eq (r : Row (ZMod q) n) (x : Fin n → ZMod q) (p : Option (Fin n)) :
    dot (coeff r p) (vec x p)=dot r.1 x := by
  unfold dot
  rw [Fin.sum_univ_succ]
  cases p with
  | none => simp [coeff,vec]
  | some j =>
    simp only [coeff,vec,Fin.cons_zero,Fin.cons_succ,Option.elim_some,Option.some.injEq,ite_mul,zero_mul]
    rw [←Finset.add_sum_erase Finset.univ (fun i => r.1 i*x i) (Finset.mem_univ j)]
    congr 1
    rw [←Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    simp only [ite_true,zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    simp [(Finset.mem_erase.mp hi).1.symm]
theorem nonzero (r : Row (ZMod q) n) : coeff r (pivot r) 0≠0 := by
  cases h : pivot r with
  | none => simp [coeff]
  | some j => simpa [coeff] using List.find?_some h
theorem restored (r : Row (ZMod q) n) (x : Fin n → ZMod q) (p : Option (Fin n)) :
    extract p (restore (vec x p) ((coeff r p,r.2),0))=p.elim x (fun j => restore x (r,j)) := by
  funext i
  have nz : (0 : Fin (n+1)) ≠ i.succ := Fin.ne_of_lt (Fin.succ_pos i)
  cases p with
  | none => simp [nz,extract,restore,put,vec]
  | some j =>
    by_cases eq : j=i
    · subst i
      simp only [extract,Option.some.injEq,if_pos rfl,Option.elim_some,restore,put,materialize_apply,dot_eq]
      simp [coeff,vec]
    · simp [nz,extract,restore,put,vec,eq]
end Foundations.ThresholdSpanReverseOperand
