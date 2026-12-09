import Definitions.Def_Foundations_RSATDF_MachAssembly
import Definitions.Def_Foundations_RSATDF_MachFSI
import Definitions.Def_Foundations_RSATDF_GenSpec

open SigabaNeo Foundations

theorem solution :
    RSATDF.PrimalityProg → RSATDF.InvModProg →
      ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ),
        fb ∈ RSA.primePairs rp.primeBits rp.e → RSA.Admissible rp →
        ∃ impl : Impl TDF.sig, TDF.Correct tp impl ∧
          (TDF.draw tp impl).map RSATDF.obs = RSATDF.idealTriples rp T fb ∧
          TDF.cost impl ≤ C * (rp.primeBits + T + tp.secBits + rp.e.size + 1) ^ d :=
  Foundations.RSATDF.MachAssembly.machines_of_specs Foundations.RSATDF.FSI.fSpec
    Foundations.RSATDF.FSI.sSpec Foundations.RSATDF.FSI.iSpec Foundations.RSATDF.Gen.gSpec
