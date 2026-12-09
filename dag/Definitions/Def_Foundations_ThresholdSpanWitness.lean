import Definitions.Def_Foundations_ThresholdSpanEliminate

/-! Compute the reconstruction coefficients of a qualified set and the
secret-preserving extension direction of an unqualified set by row
elimination over the given dense coefficient matrix. -/
namespace Foundations.ThresholdSpanWitness
open ThresholdSpanEliminate ThresholdSpanTape ThresholdSpanSharing
open PrimeShamirWords SigabaNeo.Lattices.Algo PrimeShamirTapeSchemes
variable {q k m N : ℕ} [Fact q.Prime]
abbrev Coeff := PrimeShamirWords.Form q k

def hidden (M : Fin m → Coeff (q:=q) (k:=k)) : List (Row (ZMod q) k) :=
  (List.finRange m).map (fun i => ((M i).2,-(M i).1))
def reconstruction (M : Fin m → Coeff (q:=q) (k:=k)) : List (Row (ZMod q) m) :=
  (fun i => (M i).1,1)::(List.finRange k).map (fun j => (fun i => (M i).2 j,0))

theorem extension (M : Fin N → Linear q k) (J : Finset (Fin N)) (e : Fin m ≃ J) (hj : ¬ accepts M J) :
    ∃ u,solve (hidden (fun i => coefficients (M (e i))))=some u ∧ ∀ i : J,M i (1,u)=0 := by
  let rows := fun i => coefficients (M (e i))
  have equiv (v : Fin k → ZMod q) : (∀ r∈hidden rows,holds r v) ↔ ∀ i : J,M i (1,v)=0 := by
    simp only [hidden,List.forall_mem_map,List.mem_finRange,true_implies,holds]
    rw [←e.forall_congr_right]
    apply forall_congr';intro i
    rw [←coefficients_eval]
    dsimp [PrimeShamirWords.eval,rows,dot]
    simp only [mul_one];constructor <;> intro h <;> linear_combination h
  obtain ⟨w,hw⟩ := invisible_direction M J hj
  obtain ⟨u,h,hu⟩ := solve_witness _ w ((equiv w).2 hw)
  exact ⟨u,h,(equiv u).1 hu⟩

theorem qualified (M : Fin N → Linear q k) (J : Finset (Fin N)) (e : Fin m ≃ J) (hj : accepts M J)
    (w : ℕ) (hw : 2*q≤2^w) :
    ∃ c,solve (reconstruction (fun i => coefficients (M (e i))))=some c ∧
      ∀ a r,(recovery w c).run (pack w (fun i => M (e i) (a,r)))=PMF.pure (toBits w a.val) := by
  let rows := fun i => coefficients (M (e i))
  let eqs := reconstruction rows
  obtain ⟨v,hv⟩ := reconstruct M J hj
  have val (a : ZMod q) (r : Fin k → ZMod q) :
      (∑ i : Fin m, v (e i)*M (e i) (a,r))=a := (e.sum_comp _).trans (hv a r)
  have two := solve_witness eqs (v ∘ e)
  have sat : ∀ row∈eqs,holds row (v ∘ e) := by
    simp only [eqs,reconstruction,List.forall_mem_cons,List.forall_mem_map,List.mem_finRange,true_implies]
    constructor
    · simpa [holds,dot,rows,coefficients,mul_comm] using val 1 0
    · intro j;simpa [holds,dot,rows,coefficients,mul_comm] using val 0 (Pi.single j 1)
  obtain ⟨c,hc,spec⟩ := two sat
  refine ⟨c,hc,?_⟩
  simp only [eqs,reconstruction,List.forall_mem_cons,List.forall_mem_map,List.mem_finRange,true_implies] at spec
  let L : Linear q k := ∑ i,c i • M (e i)
  have point (a : ZMod q) (r : Fin k → ZMod q) : L (a,r)=∑ i,c i*M (e i) (a,r) := by simp [L,LinearMap.sum_apply]
  have c0 : (coefficients L).1=1 := by simpa [coefficients,point,holds,dot,rows,mul_comm] using spec.1
  have cj (j : Fin k) : (coefficients L).2 j=0 := by simpa [coefficients,point,holds,dot,rows,mul_comm] using spec.2 j
  intro a r
  rw [recover hw,←point,←coefficients_eval]
  simp [PrimeShamirWords.eval,c0,cj]

end Foundations.ThresholdSpanWitness
