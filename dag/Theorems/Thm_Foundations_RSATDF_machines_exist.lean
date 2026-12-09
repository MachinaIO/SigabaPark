import Definitions.Def_Foundations_Impl_RSA

open SigabaNeo Foundations

theorem Foundations.RSATDF.machines_exist :
    ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params) (T : ℕ)
      (h : (RSA.primePairs rp.primeBits rp.e).Nonempty), RSA.Admissible rp →
      ∃ impl : Impl TDF.sig, TDF.Correct tp impl ∧
        NumberKit.Dominated ((TDF.draw tp impl).map RSATDF.obs) (RSATDF.rsaTriples rp h) 1
          (RSATDF.rsaFail rp T) ∧
        TDF.cost impl ≤ C * (rp.primeBits + T + tp.secBits + rp.e.size + 1) ^ d := by
  sorry
