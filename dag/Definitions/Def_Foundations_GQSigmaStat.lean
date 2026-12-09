import Definitions.Def_Foundations_GQSigmaProtocol
import Definitions.Def_Foundations_GQView
/-! # Statistical special HVZK in the native RSA Sigma interface
The secret nonce sampler is within 2⁻ˢ of uniform units. The honest and
simulated conversations each spend one such error around a common ideal
distribution, so one extra precision bit suffices. -/
namespace Foundations.GQSigmaProtocol
open SigabaNeo SigabaNeo.Lattices.Algo Cslib SigmaProtocol GQSigmaTape GQTape
open scoped ENNReal
theorem statistical (p : Params) (k l r e : ℕ) [NeZero (l*r)] (hl : l.Prime) (hr : r.Prime)
    (apart : l≠r) (hw : l*r<2^(k+1)) (tight : 2^(k+1)≤2*(l*r)) (he : e<2^(k+1))
    (hh : p.chalLen≤k+1) (cap : 2^p.chalLen≤e) :
    SpecialSHVZK (R k (l*r) e hw) p (impl p k (l*r) e (p.secBits+1) hw) := by
  let n := l*r
  let w := k+1
  let s := p.secBits+1
  have hn : 1<l*r := by nlinarith [hl.two_le,hr.two_le]
  refine ⟨simAccepts p k (l*r) e s hw hn he hh cap,?_⟩
  intro x y rel c hc E
  change x^e=y at rel;subst y
  rw [simulated p k (l*r) e s hw hn he _ _ hc,honest p k (l*r) e s hw hn he _ _ _ hc]
  let H := fun a : U n => (word w (a^e),word w (a*x^(val c)))
  let S := fun z : U n => (word w (z^e/(x^e)^(val c)),word w z)
  let ideal := Probability.PMF.uniformOfFintype (U n)
  let μ := GQSample.coins w s n
  have eq : ideal.map S=ideal.map H := by
    have v := PreimageSigma.simulate (PreimageSigma.power (ZMod n)ˣ e) x (val c)
    simpa [ideal,S,H,PMF.map_comp,Function.comp_def,PreimageSigma.simPair,PreimageSigma.response,PreimageSigma.power] using congrArg
      (PMF.map (fun a : U n × U n => (word w a.1,word w a.2))) v
  have dom := GQSample.sampling_error l r w s hl hr apart hw tight
  have dist (f : U n → Wd × Wd) : |((μ.map f).toOuterMeasure E).toReal-((ideal.map f).toOuterMeasure E).toReal|≤(1/2:ℝ)^s := by
    simpa [μ,ideal] using GQView.event_close (RSATDF.dominated_map dom f) (by positivity) PMF.pure E
  have a := dist H
  have b := dist S
  rw [eq] at b
  rw [abs_le] at a b
  have fin (m : PMF (Wd × Wd)) := ne_top_of_le_ne_top ENNReal.one_ne_top (ElGamal.outer_le_one m E)
  have conv : (((2:ℝ≥0∞)^p.secBits)⁻¹).toReal=2*(1/2:ℝ)^s := by
    simp [s,pow_succ,div_pow];ring
  change (μ.map S).toOuterMeasure E≤(μ.map H).toOuterMeasure E+_ ∧ _
  constructor
  · apply (ENNReal.toReal_le_toReal (fin _) (ENNReal.add_ne_top.mpr ⟨fin _,by simp⟩)).mp
    rw [ENNReal.toReal_add (fin _) (by simp),conv];linarith
  · change (μ.map H).toOuterMeasure E≤(μ.map S).toOuterMeasure E+_
    apply (ENNReal.toReal_le_toReal (fin _) (ENNReal.add_ne_top.mpr ⟨fin _,by simp⟩)).mp
    rw [ENNReal.toReal_add (fin _) (by simp),conv];linarith

theorem package (p : Params) (k l r e : ℕ) [NeZero (l*r)] (hl : l.Prime) (hr : r.Prime)
    (apart : l≠r) (hw : l*r<2^(k+1)) (tight : 2^(k+1)≤2*(l*r)) (he : e<2^(k+1))
    (hz : 0<p.chalLen) (hh : p.chalLen≤k+1) (cap : 2^p.chalLen≤e) (hp : e.Prime) :
    let J := impl p k (l*r) e (p.secBits+1) hw
    Correct (R k (l*r) e hw) p J ∧ SpecialSound (R k (l*r) e hw) p J ∧ SpecialSHVZK (R k (l*r) e hw) p J :=
  ⟨correct p k (l*r) e _ hw (by nlinarith [hl.two_le,hr.two_le]) he hh cap,
    sound p k (l*r) e _ hw (by nlinarith [hl.two_le,hr.two_le]) he hz hh hp,
    statistical p k l r e hl hr apart hw tight he hh cap⟩
end Foundations.GQSigmaProtocol
