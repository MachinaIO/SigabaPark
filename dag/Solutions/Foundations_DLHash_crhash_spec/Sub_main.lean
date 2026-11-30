import Definitions.Def_Foundations_DLHash_Post
import Theorems.Thm_Foundations_DLHash_machines_exist

open SigabaNeo Foundations

theorem solution :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (secBits t k : ℕ), P.Valid →
      (2 : ℝ) ^ secBits * ((1 + (P.q : ℝ) / 2 ^ t) * DLHash.factor P secBits (DLHashM.postM P)) ≤
        2 ^ k →
      ∃ u : Submission (CRHash (DLHash.params P secBits)) DLHash.dlRegistry,
        u.deps (0 : Fin 2) = [] ∧ u.deps (1 : Fin 2) = [DLHash.dlPremise P k] ∧
        u.N ≤ C * (P.width + t + secBits + 1) ^ d ∧
        Spec (CRHash (DLHash.params P secBits)) DLHash.dlRegistry u := by
  obtain ⟨C, d, hm⟩ := Foundations.DLHash.machines_exist
  refine ⟨C, d, fun P secBits t k hv hpar => ?_⟩
  obtain ⟨impl, hl, hc⟩ := hm P secBits t hv
  exact ⟨DLHash.submission P secBits impl _ k, rfl, rfl, le_rfl,
    DLHashM.spec_of_laws P secBits impl t _ k hv hl hc hpar⟩
