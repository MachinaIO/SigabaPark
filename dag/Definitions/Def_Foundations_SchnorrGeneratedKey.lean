import Definitions.Def_Foundations_IDPublicWitness
import Definitions.Def_Foundations_SchnorrGeneratedViews
/-! # Generated Schnorr public keys and the uniform discrete-log challenge
A bounded key generator incurs its pointwise domination factor in the one-way game. -/
namespace Foundations.SchnorrGeneratedKey
open SigabaNeo Cslib DLog Schnorr SchnorrID NumberKit SigmaProtocol SchnorrGeneratedViews
open scoped ENNReal
open Classical in
theorem uniform_key (P : ZpParams) (p : Params) (d : ID.Params) (t : ℕ) (hv : P.Valid) (B : Machine) :
    (IDPublicWitness.oneWay (rel P) d (I P p d t) (decode P hv) B true).toReal≤
      (1+(P.q:ℝ)/2^t)*(DLog.dl.problem P).gain B := by
  classical
  let win := fun a : ℕ => (B.run (P.elt a)).toOuterMeasure
    {w | ∃ b : P.desc.Exp,P.desc.elt b.val=P.desc.elt a ∧ w=P.desc.encScalar b.val}
  have dominate := tsum_mul_le_of_dominated (expSampler_dominated hv.2.1.pos t) win (fun a => DLHash.toOM_le_one _ _)
  simp only [ENNReal.ofReal_zero,add_zero] at dominate
  have winBound := Split.tsum_mul_le_one (uniformZ P.q) win (fun a => DLHash.toOM_le_one _ _)
  have fin : (∑' a,uniformZ P.q a*win a)≠⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top winBound
  have point (a : ℕ) :
      ((B.run (vkOf P a)).map (fun w => decide ((rel P).IsWitWord w (decode P hv (vkOf P a)))) true)≤win a := by
    rw [Split.map_apply_true]
    unfold win
    rw [elt_eq P a]
    apply PMF.toOuterMeasure_mono
    intro w hw
    obtain ⟨hw,_⟩ := hw
    change decide ((rel P).IsWitWord w (decode P hv (vkOf P a)))=true at hw
    rw [decide_eq_true_eq,decoded] at hw
    obtain ⟨b,word,relb⟩ := hw
    refine ⟨b,?_,?_⟩
    · change P.elt b.val=P.elt a
      rw [elt_eq,elt_eq]
      apply congrArg (grp P)
      change (Schnorr.gen P^a).val=P.g^b.val%P.p at relb
      simpa only [Schnorr.gen,←Nat.cast_pow,ZMod.val_natCast] using relb.symm
    · exact word.symm
  have score : IDPublicWitness.oneWay (rel P) d (I P p d t) (decode P hv) B true≤∑' a,expSampler P.q t a*win a := by
    rw [IDPublicWitness.oneWay,(SchnorrIDM.IDImpl.lawsC (p:=d) (ℓ:=p.chalLen) (t:=t) hv).gen,PMF.bind_map,PMF.bind_apply]
    exact ENNReal.tsum_le_tsum (fun a => mul_le_mul_right (point a) _)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) (score.trans dominate)
  rw [SchnorrID.gain_eq]
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤1+(P.q:ℝ)/2^t)] using h
end Foundations.SchnorrGeneratedKey
