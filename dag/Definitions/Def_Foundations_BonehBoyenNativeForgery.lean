import Definitions.Def_Foundations_BonehBoyenAdaptiveForgery

/-! # Averaging the adaptive sampling loss over native signature keys
The signature game samples its key pair through its ordinary setup slot.
Only the generated secret-key encoding is used in the signing simulation.
The projection includes the unchanged final verifier and the native strong
freshness test.
-/
namespace Foundations.BonehBoyen.NativeForgery
open SigabaNeo SigabaNeo.Lattices.Algo Cslib
open scoped ENNReal
open AdaptiveForgery

structure Key (g : Group) where
  pk : Word
  a : Fin g.q
  b : Fin g.q
  H : Pairing.BasePoint
def wire (g : Group) (x : Key g) := (x.pk,RandomSigner.skWord g x.a x.b x.H)

noncomputable def idealGame (g : Group) (p : Signature.Params) (I : Impl Signature.sig)
    (D : PMF (Key g)) (Q : ℕ) (A : Machine 1) : PMF Signature.Outcome :=
  D.bind fun x => (A.runWith (oracle p Q (ideal g x.a x.b x.H))
    (encodeTuple [Signature.paramsWord p,x.pk]) []).bind (verdict p I x.pk)

theorem mass (g : Group) (hv : g.curve.Valid) (hq : 2<g.q) (p : Signature.Params)
    (I : Impl Signature.sig) (l t Q : ℕ)
    (hi : I.machine .sign = (RandomSigner.stage g (Signature.paramsWord p).length l t).M)
    (hl : l≤g.q.log2) (lens : ∀ m, Signature.IsMsg p m → m.length=l)
    (D : PMF (Key g)) (gen : Signature.keyGen p I=D.map (wire g))
    (red : ∀ x ∈ D.support, CurvePoint.reduced g.curve x.H) (A : Machine 1) (z : Signature.Outcome) :
    Signature.forgeExp p I (some Q) A z ≤ ENNReal.ofReal (1+((g.q-1 : ℕ):ℝ)/2^t)^Q *
      idealGame g p I D Q A z := by
  rw [Signature.forgeExp,gen,PMF.bind_map,idealGame,PMF.bind_apply,PMF.bind_apply,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro x
  by_cases hx : x ∈ D.support
  · exact (mul_le_mul_right (fixed_forgery g hv hq p I l t Q hi hl lens x.a x.b x.H (red x hx) x.pk A z)
      (D x)).trans_eq (by ac_rfl)
  · simp [(PMF.apply_eq_zero_iff ..).mpr hx]

theorem strong (g : Group) (hv : g.curve.Valid) (hq : 2<g.q) (p : Signature.Params)
    (I : Impl Signature.sig) (l t Q : ℕ)
    (hi : I.machine .sign = (RandomSigner.stage g (Signature.paramsWord p).length l t).M)
    (hl : l≤g.q.log2) (lens : ∀ m, Signature.IsMsg p m → m.length=l)
    (D : PMF (Key g)) (gen : Signature.keyGen p I=D.map (wire g))
    (red : ∀ x ∈ D.support, CurvePoint.reduced g.curve x.H) (A : Machine 1) :
    prob (Signature.forgeExp p I (some Q) A) (Signature.StronglyWins p) ≤
      (1+((g.q-1 : ℕ):ℝ)/2^t)^Q * prob (idealGame g p I D Q A) (Signature.StronglyWins p) := by
  let c : ℝ := 1+((g.q-1 : ℕ):ℝ)/2^t
  have hc : 0≤c := by dsimp [c];positivity
  let event := {z | Signature.StronglyWins p z}
  have obs : (Signature.forgeExp p I (some Q) A).toOuterMeasure event ≤
      (ENNReal.ofReal c)^Q * (idealGame g p I D Q A).toOuterMeasure event := by
    classical
    rw [PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply,← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro z
    by_cases h : z ∈ event
    · simpa [Set.indicator_of_mem h,c] using mass g hv hq p I l t Q hi hl lens D gen red A z
    · simp [Set.indicator_of_notMem h]
  have e := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (ElGamal.outer_le_one _ _))) obs
  simpa only [prob,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hc,c,event] using e

end Foundations.BonehBoyen.NativeForgery
