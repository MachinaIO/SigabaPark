import Definitions.Def_Foundations_SchnorrGeneratedLaws
import Definitions.Def_Foundations_IDStatisticalBank
/-! # Compiled repeated Schnorr reduction on generated keys
The inverter is run on the actual uniform discrete-log problem. The
bounded exponent sampler costs q/2^t per transcript and at most the factor
1+q/2^t on the generated public-key distribution. -/
namespace Foundations.SchnorrGeneratedDL
open SigabaNeo Cslib DLog Schnorr SchnorrID NumberKit SigmaProtocol SchnorrGeneratedViews
open scoped ENNReal
attribute [local irreducible] IDHonestReply.limit SchnorrIDM.IDImpl.implI SchnorrM.SchnorrImpl.impl SchnorrGeneratedViews.sampler IDRepeatedHost.real IDPublicWitness.build
set_option maxRecDepth 8192
private theorem uniformOutcome (r : ℕ) (P : ZpParams) (p : Params) (d : ID.Params) (t : ℕ) (hv : P.Valid) (A : Machine 4) :
    IDStatisticalOutcome.outcome r (rel P) p (J P p t) d (I P p d t) A (sampler P p d t) (decode P hv) ≤
      (1+(P.q:ℝ)/2^t)*(DLog.dl.problem P).gain (machine r P p d t A) := by
  unfold IDStatisticalOutcome.outcome machine
  exact SchnorrGeneratedKey.uniform_key P p d t hv _
theorem bound (r : ℕ) (P : ZpParams) (p : Params) (d : ID.Params) (t : ℕ) (hv : P.Valid)
    (cap : 2^p.chalLen≤P.q) (A : Machine 4) :
    let ε := ((IDRepeatedHost.real r d (I P p d t) A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome) true).toReal
    ∃ u : ℝ,0≤u ∧ u≤1 ∧ ε≤u+A.time*((P.q:ℝ)/2^t) ∧
      u^2/r-u/2^p.chalLen≤(1+(P.q:ℝ)/2^t)*(DLog.dl.problem P).gain (machine r P p d t A) := by
  let y := decode P hv
  have H := IDStatisticalBank.security r (rel P) p (J P p t)
    (specialSound_of_laws hv cap (SchnorrM.SchnorrImpl.laws p t hv cap)) d (I P p d t) A (sampler P p d t) y
    (fun _ => cutW P) (SchnorrGeneratedLaws.decodedKey P p d t hv)
    (SchnorrGeneratedLaws.verifier P p d t hv cap) ((P.q:ℝ≥0∞)/2^t) (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (pow_ne_zero _ two_ne_zero))
    (SchnorrGeneratedLaws.defect P p d t hv cap) (SchnorrGeneratedLaws.bounded P p d t hv cap)
  obtain ⟨u,lo,hi,loss,win⟩ := H
  exact ⟨u,lo,hi,by simpa only [IDStatisticalOutcome.real,ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_natCast] using loss,
    win.trans (uniformOutcome r P p d t hv A)⟩
end Foundations.SchnorrGeneratedDL
