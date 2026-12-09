import Definitions.Def_Foundations_MerklePuzzleTranscript

/-! # Dependence of the per-puzzle uniqueness tests in Protocol 10.1

Every puzzle of a protocol execution uses the same ideal-cipher column for
its marker. Consequently the complete relation of candidate keys to public
puzzle slots is determined by one column with exactly one block per key,
regardless of the number of public slots. This identifies a distinction
between the shared ideal cipher and an independent slot-key equality oracle.
-/
namespace Foundations.MerklePuzzleMarkerColumn
open MerklePuzzle

theorem fibre {K M : Type} [Fintype K] [DecidableEq M] (E : K → Equiv.Perm M)
    (zero marker : M) :
    candidates E zero marker = Finset.univ.filter (fun k => E k zero=marker) := by
  ext k
  simp only [candidates,Finset.mem_filter,Finset.mem_univ,true_and]
  exact (E k).symm_apply_eq.trans eq_comm

theorem sufficient {I K M : Type} [Fintype K] [DecidableEq M] (E G : K → Equiv.Perm M)
    (zero : M) (markers : I → M) (same : ∀ k,E k zero=G k zero) :
    (fun i => candidates E zero (markers i)) = (fun i => candidates G zero (markers i)) := by
  funext i
  rw [fibre,fibre]
  simp [same]

theorem joint_structure {I K M : Type} [Fintype K] [DecidableEq M] (E : K → Equiv.Perm M)
    (zero : M) (markers : I → M) :
    (∀ i j, markers i=markers j → candidates E zero (markers i)=candidates E zero (markers j)) ∧
    (∀ i j, markers i≠markers j → Disjoint (candidates E zero (markers i)) (candidates E zero (markers j))) := by
  constructor
  · intro i j eq;rw [eq]
  · intro i j neq
    rw [fibre,fibre,Finset.disjoint_left]
    intro k hi hj
    exact neq ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)

end Foundations.MerklePuzzleMarkerColumn
