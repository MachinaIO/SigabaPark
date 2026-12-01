import Definitions.Def_Foundations_ThresholdBLSShapePacket

/-! A single solver at public row and column caps returns a kernel direction
for every admissible, source-selected grouped span system. -/
namespace Foundations.ThresholdBLSRectangularKernel
open SigabaNeo SigabaNeo.Tape.Prog Cslib ThresholdBLSSelection ThresholdSpanTape
open ThresholdBLSGroupedKernel ThresholdSpanEliminate ThresholdBLSShapePacket
variable {q d D R n : ℕ} [Fact q.Prime]
def restrict (hd : d≤D) (u : Fin D → ZMod q) (j : Fin d) := u (Fin.castLE hd j)
theorem dotPadded (hd : d≤D) (v : Fin d → ZMod q) (u : Fin D → ZMod q) :
    dot (extend D v) u=dot v (restrict hd u) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hd
  unfold dot
  rw [Fin.sum_univ_add]
  simp [extend,restrict,Fin.castAdd,Fin.natAdd]

def rowAt (D : ℕ) (rs : List (Equation q d)) (i : Fin R) : Equation q D :=
  (rs[i.val]?).elim (0,0) (padded D)
theorem getRow (rs : List (Equation q d)) {r : Equation q d} (mem : r∈rs) (hR : rs.length≤R) :
    ∃ j : Fin R, rowAt D rs j=padded D r := by
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  exact ⟨⟨i,hi.trans_le hR⟩,by simp [rowAt,List.getElem?_eq_getElem hi,eq]⟩

theorem witness (rs : List (Equation q d)) (hD : d≤D) (hR : rs.length≤R)
    (v : Fin d → ZMod q) (sol : ∀ r∈rs,ThresholdSpanEliminate.holds r v) :
    ∃ u : Fin D → ZMod q,solve (List.ofFn (rowAt D rs (R:=R)))=some u ∧ ∀ r∈rs,ThresholdSpanEliminate.holds r (restrict hD u) := by
  have rv : restrict hD (extend D v)=v := by funext i;simp [restrict,extend]
  obtain ⟨u,result,h⟩ := solve_witness (List.ofFn (rowAt D rs (R:=R))) (extend D v) (by
    intro r mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    by_cases hj : j.val<rs.length
    · simp only [rowAt,List.getElem?_eq_getElem hj,Option.elim_some,padded,ThresholdSpanEliminate.holds,dotPadded hD,rv]
      exact sol _ (List.getElem_mem _)
    · simp [rowAt,List.getElem?_eq_none (Nat.le_of_not_gt hj),ThresholdSpanEliminate.holds,dot])
  refine ⟨u,result,fun r mem => ?_⟩
  obtain ⟨j,e⟩ := getRow (D:=D) rs mem hR
  simpa only [e,padded,ThresholdSpanEliminate.holds,dotPadded hD] using h (rowAt D rs j) (List.mem_ofFn.mpr ⟨j,rfl⟩)

variable (counts : Fin n → ℕ) (M : Row counts → Linear q d)
theorem solved (J : Finset (Fin n)) (denied : ¬ThresholdSpanSharing.accepts M (ThresholdBLSSpan.rows Sigma.fst J))
    (hD : d≤D) (hR : (List.ofFn counts).sum≤R) :
    ∃ u : Fin D → ZMod q,((ThresholdSpanCompleteSolver.machine q D R).M.run
      (encodeTuple [ThresholdBLSKernelLayout.dense (CurveField.W q) (rowAt D (ThresholdBLSPackedKernel.rows counts M J) (R:=R))])).map
        (ThresholdSpanCompleteSolver.decode q D)=PMF.pure (some u) ∧
      ∀ i : Row counts,i.1∈J → M i (1,restrict hD u)=0 := by
  let rs := ThresholdBLSPackedKernel.rows counts M J
  obtain ⟨v,_,hz⟩ := ThresholdBLSPackedKernel.kernel counts M J denied
  have corr (f : Linear q d) (x : Fin d → ZMod q) : ThresholdSpanEliminate.holds (equation f) x ↔ f (1,x)=0 := by
    rw [←coefficients_eval]
    simp [ThresholdSpanEliminate.holds,equation,dot,PrimeShamirWords.eval]; exact ⟨fun h => by rw [h];ring,fun h => by linear_combination h⟩
  have hw : ∀ r∈rs,ThresholdSpanEliminate.holds r v := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    split
    · rename_i hi
      exact (corr _ _).2 (hz i hi)
    · simp [ThresholdBLSPackedKernel.zeroEq,ThresholdSpanEliminate.holds,dot]
  have rowsLen : rs.length≤R := by simpa [rs,ThresholdBLSPackedKernel.rows,ThresholdBLSGroupReply.length_order] using hR
  obtain ⟨u,good,h⟩ := witness rs hD rowsLen v hw
  refine ⟨u,(ThresholdSpanCompleteSolver.run (rowAt D rs (R:=R))).trans (congrArg PMF.pure good),?_⟩
  intro i hi
  apply (corr ..).1
  exact h _ (List.mem_map.mpr ⟨i,ThresholdBLSGroupedKernel.member counts i,by simp [hi]⟩)
end Foundations.ThresholdBLSRectangularKernel
