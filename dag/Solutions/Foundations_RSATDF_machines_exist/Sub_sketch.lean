import Definitions.Def_Foundations_RSATDF_Sampler
import Theorems.Thm_Foundations_RSATDF_primality_prog
import Theorems.Thm_Foundations_RSATDF_machines_of_primality

open SigabaNeo Foundations

theorem solution :
    ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params) (T : ℕ)
      (h : (RSA.primePairs rp.primeBits rp.e).Nonempty), RSA.Admissible rp →
      ∃ impl : Impl TDF.sig, TDF.Correct tp impl ∧
        NumberKit.Dominated ((TDF.draw tp impl).map RSATDF.obs) (RSATDF.rsaTriples rp h) 1
          (RSATDF.rsaFail rp T) ∧
        TDF.cost impl ≤ C * (rp.primeBits + T + tp.secBits + rp.e.size + 1) ^ d := by
  obtain ⟨C, d, hm⟩ := Foundations.RSATDF.machines_of_primality Foundations.RSATDF.primality_prog
  refine ⟨C, d, fun tp rp T h hadm => ?_⟩
  obtain ⟨impl, hcorr, hlaw, hcost⟩ := hm tp rp T h.choose h.choose_spec hadm
  refine ⟨impl, hcorr, ?_, hcost⟩
  rw [hlaw]
  exact RSATDF.idealTriples_dominated rp h (by have := hadm.1; omega) T _
