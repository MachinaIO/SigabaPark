import Definitions.Def_Foundations_IDNamedFork

/-! A native verifier-query machine can use private coins between any two
queries. A replay keeps exactly the coins used to reach its marked query.
Later coins and verifier answers may both change without changing the query. -/
namespace Foundations.SigmaBookCoinMark
open SigabaNeo Cslib IDNamedFork Turing
theorem extendsLog {B h : ℕ} (A : Machine 1) (x pre suffix : W) (v : Fin B → C h) :
    ∃ rest,(evaluate A x (pre++suffix) v).2=(evaluate A x pre v).2++rest := by
  unfold evaluate program MultiTapePTM.runCoins MultiTapePTM.runFromCoins
  simp only [OracleComp.runWithAnswers_map,MultiTapePTM.runConfigFromCoins_append,OracleComp.runWithAnswers_bind]
  exact ⟨_,rfl⟩
theorem stable {B h : ℕ} (A : Machine 1) (x pre oldCoins newCoins : W) (v v' : Fin B → C h)
    (j : Fin B) (t : W) (reached : (evaluate A x pre v).2[j.val]?=some t)
    (same : ∀ i<j,v i=v' i) :
    (evaluate A x (pre++oldCoins) v).2[j.val]?=some t ∧
    (evaluate A x (pre++newCoins) v').2[j.val]?=some t := by
  have next := (shared A x pre j v v' same).symm.trans reached
  constructor
  all_goals obtain ⟨r,eq⟩ := extendsLog A x pre _ _;rw [eq,List.getElem?_append_left]
  all_goals first | exact reached | exact next | exact (List.getElem?_eq_some_iff.mp reached).1 | exact (List.getElem?_eq_some_iff.mp next).1
end Foundations.SigmaBookCoinMark
