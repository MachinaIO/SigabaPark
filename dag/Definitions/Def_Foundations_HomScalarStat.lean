import Definitions.Def_Foundations_HomScalarProtocol
import Definitions.Def_Foundations_GQView
/-! # Special statistical HVZK for bounded-coin homomorphism sampling
One extra precision bit covers approximation of the two transcript laws. -/
namespace Foundations.HomScalarProtocol
open SigabaNeo Cslib SigmaProtocol HomSigmaTape HomScalarOps
open scoped ENNReal
variable {G H : Type} [CommGroup G] [CommGroup H] {D : Encoding G H} {f : G →* H}
variable {K : Kit} {μ : PMF G}
theorem statistical [Fintype G] (L : Operations D f K μ) (p : Params) (h : p.chalLen=K.challenge)
    (dom : NumberKit.Dominated μ (Probability.PMF.uniformOfFintype G) 1 ((1/2:ℝ)^(p.secBits+1))) :
    SpecialSHVZK (relation D f) p (J D f K p) := by
  refine ⟨simAccepts L p h,?_⟩
  intro x y rel c hc E
  change f x=y at rel;subst y
  rw [simulated L _ _ _ (hc.trans h),honest L _ _ _ _ (hc.trans h)]
  let s := p.secBits+1
  let Honest := fun a : G => (D.dst (f a),D.src (a*x^(value c)))
  let Sim := fun z : G => (D.dst (f z/(f x)^(value c)),D.src z)
  let ideal := Probability.PMF.uniformOfFintype G
  have eq : ideal.map Sim=ideal.map Honest := by
    simpa [ideal,Sim,Honest,PMF.map_comp,Function.comp_def,PreimageSigma.simPair,PreimageSigma.response] using congrArg
      (PMF.map (fun a : H × G => (D.dst a.1,D.src a.2))) (PreimageSigma.simulate f x (value c))
  have dist (g : G → W × W) : |((μ.map g).toOuterMeasure E).toReal-((ideal.map g).toOuterMeasure E).toReal|≤(1/2:ℝ)^s := by
    simpa [ideal,s] using GQView.event_close (RSATDF.dominated_map dom g) (by positivity) PMF.pure E
  have a := dist Honest
  have b := dist Sim
  rw [eq] at b
  rw [abs_le] at a b
  have fin (m : PMF (W × W)) := ne_top_of_le_ne_top ENNReal.one_ne_top (ElGamal.outer_le_one m E)
  have conv : (((2:ℝ≥0∞)^p.secBits)⁻¹).toReal=2*(1/2:ℝ)^s := by
    simp [s,pow_succ,div_pow];ring
  change (μ.map Sim).toOuterMeasure E≤(μ.map Honest).toOuterMeasure E+_ ∧ _
  constructor
  · apply (ENNReal.toReal_le_toReal (fin _) (ENNReal.add_ne_top.mpr ⟨fin _,by simp⟩)).mp
    rw [ENNReal.toReal_add (fin _) (by simp),conv];linarith
  · change (μ.map Honest).toOuterMeasure E≤(μ.map Sim).toOuterMeasure E+_
    apply (ENNReal.toReal_le_toReal (fin _) (ENNReal.add_ne_top.mpr ⟨fin _,by simp⟩)).mp
    rw [ENNReal.toReal_add (fin _) (by simp),conv];linarith
theorem package [Fintype G] [Fintype H] (O : HomScalarExtraction.Ops)
    (L : Operations D f (HomScalarExtraction.kit O (Nat.card H)) μ) (p : Params)
    (h : p.chalLen=O.challenge) (least : 2^O.challenge≤(Nat.card G*Nat.card H).minFac)
    (dom : NumberKit.Dominated μ (Probability.PMF.uniformOfFintype G) 1 ((1/2:ℝ)^(p.secBits+1))) :
    let I := J D f (HomScalarExtraction.kit O (Nat.card H)) p
    Correct (relation D f) p I ∧ SpecialSound (relation D f) p I ∧ SpecialSHVZK (relation D f) p I :=
  ⟨correct L p h,sound O p h L least,statistical L p h dom⟩
end Foundations.HomScalarProtocol
