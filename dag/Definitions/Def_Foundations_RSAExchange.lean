import Definitions.Def_Foundations_TrapdoorExchange
import Definitions.Def_Foundations_RSAExchangeBases
import Definitions.Def_Foundations_RSATDF_MachAssembly
import Definitions.Def_Foundations_RSATDF_MachFSI
import Definitions.Def_Foundations_RSATDF_GenSpec
import Definitions.Def_Foundations_RSATDF_InvModProg
import Definitions.Def_Foundations_RSATDF_MRProg

/-! # Anonymous RSA key exchange
Boneh–Shoup §10.3.1. Alice transmits her RSA public key, Bob sends the RSA image
of a sampled secret, and Alice recovers it by inversion. The bounded sampler
uses T trials and an admissible public fallback pair. Its defect and both
input-reformatting costs are charged in the concrete bit-security conditions.
-/
namespace Foundations.RSAExchange
open SigabaNeo Foundations RSATDF

theorem construct :
    ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ),
    fb ∈ RSA.primePairs rp.primeBits rp.e → RSA.Admissible rp →
    ∃ I : Impl TDF.sig, TDF.Correct tp I ∧
      (TDF.draw tp I).map obs = idealTriples rp T fb ∧
      TDF.cost I ≤ C * (rp.primeBits + T + tp.secBits + rp.e.size + 1)^d ∧
      ∀ q : KeyExchange.Params,
      KeyExchange.cost (TrapdoorExchange.impl tp q I) ≤ TrapdoorExchange.implementationBound tp q I ∧
      prob (KeyExchange.execute q (TrapdoorExchange.impl tp q I)) (fun e => e.kA=e.kB) = 1 ∧
      ∀ k : ℕ, RSAAssumption.HardAt rp k →
      (2 : ℝ)^tp.secBits * (reformatFactor tp rp + 2^k * rsaFail rp T) ≤ 2^k →
      (2 : ℝ)^q.secBits * TrapdoorExchange.factor tp q I ≤ 2^tp.secBits →
      KeyExchange.EavesdropSecure q (TrapdoorExchange.impl tp q I) := by
  obtain ⟨C,d,build⟩ := MachAssembly.machines_of_specs FSI.fSpec FSI.sSpec FSI.iSpec Gen.gSpec
    (MRProg.primalityProg_of_basesNZ (RSAExchangeBases.bases RSAExchangeBases.half)) InvModP.invModProg
  refine ⟨C,d,?_⟩
  intro tp rp T fb hfb hr
  obtain ⟨I,correct,law,cost⟩ := build tp rp T fb hfb hr
  refine ⟨I,correct,law,cost,fun q => ⟨TrapdoorExchange.implementation_cost ..,
    TrapdoorExchange.agree tp q I correct,?_⟩⟩
  intro k hk hbits hcost
  have hl : 1 ≤ rp.primeBits := (by decide : 1 ≤ 3).trans hr.1
  have dom := idealTriples_dominated rp ⟨fb,hfb⟩ hl T fb
  rw [←law] at dom
  have ow := oneWay_of_dominated tp rp ⟨fb,hfb⟩ I zero_le_one (rsaFail_nonneg rp hl T)
    dom hk (by simpa using hbits)
  intro A
  have he : KeyExchange.advantage q (TrapdoorExchange.impl tp q I) A =
      TDF.owAdv tp I (TrapdoorExchange.reduce tp q I A) := by
    unfold KeyExchange.advantage TDF.owAdv TDF.powAdv
    rw [TrapdoorExchange.equal_game tp q I correct A]
  exact NumberKit.winBits_of_reduction (c := 1) (δ := 0) (by norm_num) (by norm_num)
    A.one_le_cost (by simpa using he.le) (TrapdoorExchange.reduction_cost tp q I A)
    (ow (TrapdoorExchange.reduce tp q I A)) (by simpa using hcost)

end Foundations.RSAExchange
