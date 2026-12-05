import Definitions.Def_Foundations_RSATDF_InvMod
import Theorems.Thm_Foundations_RSATDF_inv_mod_prog
import Theorems.Thm_Foundations_RSATDF_machines_of_progs

open SigabaNeo Foundations

theorem solution :
    RSATDF.PrimalityProg →
      ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ),
        fb ∈ RSA.primePairs rp.primeBits rp.e → RSA.Admissible rp →
        ∃ impl : Impl TDF.sig, TDF.Correct tp impl ∧
          (TDF.draw tp impl).map RSATDF.obs = RSATDF.idealTriples rp T fb ∧
          TDF.cost impl ≤ C * (rp.primeBits + T + tp.secBits + rp.e.size + 1) ^ d :=
  fun h => Foundations.RSATDF.machines_of_progs h Foundations.RSATDF.inv_mod_prog
