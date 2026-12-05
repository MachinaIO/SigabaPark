import Definitions.Def_Foundations_ThresholdBLSGroupedRows
import Definitions.Def_Foundations_ThresholdSpanEliminate

/-! The runtime owner bitmap prepares the augmented equations in the order consumed
by row elimination. An unqualified coalition's returned vector masks all of its rows. -/
namespace Foundations.ThresholdBLSGroupedKernel
open SigabaNeo Cslib ThresholdSpanTape ThresholdBLSSelection ThresholdBLSGroupReply
open SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes
variable {n d q : ℕ} [Fact q.Prime] (counts : Fin n → ℕ)
abbrev Equation (q d : ℕ) := ThresholdSpanEliminate.Row (ZMod q) d
noncomputable def equation (f : Linear q d) : Equation q d :=
  ((coefficients f).2,-(coefficients f).1)
def word (w : ℕ) (r : Equation q d) := pack w r.1 ++ toBits w r.2.val

variable (M : Row counts → Linear q d) (J : Finset (Fin n))
noncomputable def system := ((order counts).filter (fun i => decide (i.1 ∈ J))).map
  (fun i => equation (M i))

theorem member (i : Row counts) : i ∈ order counts := by
  rcases i with ⟨a,b⟩
  apply List.mem_flatten.mpr
  exact ⟨_,List.mem_ofFn.mpr ⟨a,rfl⟩,List.mem_ofFn.mpr ⟨b,rfl⟩⟩

theorem holds (f : Linear q d) (u : Fin d → ZMod q) :
    ThresholdSpanEliminate.holds (equation f) u ↔ f (1,u)=0 := by
  rw [←coefficients_eval]
  simp only [ThresholdSpanEliminate.holds,equation,ThresholdSpanEliminate.dot,
    PrimeShamirWords.eval,mul_one]
  constructor <;> intro h <;> linear_combination h

theorem kernel (denied : ¬ ThresholdSpanSharing.accepts M (ThresholdBLSSpan.rows Sigma.fst J)) :
    ∃ u,ThresholdSpanEliminate.solve (system counts M J)=some u ∧
      ∀ i : Row counts,i.1∈J → M i (1,u)=0 := by
  obtain ⟨v,hv⟩ := ThresholdSpanSharing.invisible_direction M _ denied
  obtain ⟨u,hu,good⟩ := ThresholdSpanEliminate.solve_witness (system counts M J) v (by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    apply (holds _ _).2
    exact hv ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,of_decide_eq_true (List.mem_filter.mp hi).2⟩⟩)
  refine ⟨u,hu,fun i hi => (holds _ _).1 (good _ ?_)⟩
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨member counts i,decide_eq_true hi⟩)

theorem prepare (w : ℕ) :
    (ThresholdBLSGroupedRows.machine counts (fun i => word w (equation (M i)))).run
      (List.ofFn (fun i => decide (i ∈ J))) =
      PMF.pure (encodeTuple ((system counts M J).map (word w))) := by
  simpa [system,List.map_map,Function.comp_def] using ThresholdBLSGroupedRows.run counts
    (fun i => word w (equation (M i))) (fun i => decide (i ∈ J))

private theorem owner_sum (xs : List ℕ) :
    (xs.map (fun x => x+x+8)).sum=2*xs.sum+8*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem constant_sum {α : Type} (xs : List α) (k : ℕ) :
    (xs.map (fun _ => k)).sum=xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.succ_mul,Nat.add_comm]

theorem prepare_cost (w : ℕ) :
    let R := (List.ofFn counts).sum
    (ThresholdBLSGroupedRows.machine counts (fun i => word w (equation (M i)))).cost ≤
      500000*(1000000000000000000*(n+(2*R+8*n)+12)^3)*
        (1000000000000000000*(R+R*(2*(w*d+w)+1+8)+12)^3) := by
  simpa only [word,List.length_append,pack_length,length_toBits,owner_sum,List.length_ofFn,
    constant_sum,length_order] using
    ThresholdBLSGroupedRows.cost counts (fun i => word w (equation (M i)))

end Foundations.ThresholdBLSGroupedKernel
