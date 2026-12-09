import Definitions.Def_Foundations_RSATDF_InvMod

open SigabaNeo Foundations

theorem Foundations.RSATDF.machines_of_progs :
    RSATDF.PrimalityProg → RSATDF.InvModProg →
      ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ),
        fb ∈ RSA.primePairs rp.primeBits rp.e → RSA.Admissible rp →
        ∃ impl : Impl TDF.sig, TDF.Correct tp impl ∧
          (TDF.draw tp impl).map RSATDF.obs = RSATDF.idealTriples rp T fb ∧
          TDF.cost impl ≤ C * (rp.primeBits + T + tp.secBits + rp.e.size + 1) ^ d := by
  sorry
