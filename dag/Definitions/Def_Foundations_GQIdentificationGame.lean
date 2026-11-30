import Definitions.Def_Foundations_GQThreeChannel
import Definitions.Def_Foundations_GQSample

/-! # The three-channel GQ identification game with finite-bit key sampling
Boneh–Shoup Theorem 19.14 and Examples 19.5–19.6. The left side uses ID.exp
and its actual generated key distribution. The right side uses a uniform RSA
unit. The separate error term counts the sampler's bounded resampling budget. -/
namespace Foundations.GQIdentificationGame
open SigabaNeo Cslib GQTape NumberKit IDDirectBridge GQThreeChannel
open scoped ENNReal
noncomputable def wins (p : ID.Params) (I : Impl ID.sig) (A : Machine 3) :=
  (ID.exp p I ID.Attack.direct A).map fun o => o.2.won

theorem keys (p : ID.Params) (I : Impl ID.sig) (w n e : ℕ) (A : Machine 3) (μ : PMF (U n))
    (gen : ID.gen p I=μ.map (key w e)) : wins p I A=μ.bind (honest p I w n e A) := by
  unfold wins ID.exp
  rw [gen,PMF.bind_map,PMF.map_bind];rfl

theorem actual (p : ID.Params) (I : Impl ID.sig) (w h n e : ℕ) [NeZero n]
    (hn : 1<n) (hw : n<2^w) (hh : 0<h) (hp : e.Prime) (cop : (Nat.card (U n)).Coprime e)
    (keep : W → W) (hl : ∀ y : U n,Laws p I h (word w y) keep (Good w h e keep y)) (A : Machine 3)
    (μ : PMF (U n)) (δ : ℝ) (nonneg : 0≤δ) (gen : ID.gen p I=μ.map (key w e))
    (sample : Dominated μ (Probability.PMF.uniformOfFintype (U n)) 1 δ) :
    prob (ID.exp p I ID.Attack.direct A) (fun r => r.2.won=true) ≤
      δ+1/2^h+Real.sqrt (((Probability.PMF.uniformOfFintype (U n)).bind (solve p w h n e A)) true).toReal := by
  let U₀ := Probability.PMF.uniformOfFintype (U n)
  let f := honest p I w n e A
  let ε := (U₀.bind f true).toReal
  let ρ := (U₀.bind (solve p w h n e A) true).toReal
  have machine := GQThreeChannel.uniform p I w h n e hn hw hh hp cop keep hl A
  change ε^2-ε/2^h≤ρ at machine
  have gap : ε≤1/2^h+Real.sqrt ρ := by
    by_contra! contra
    have pos : (0:ℝ)≤1/2^h := by positivity
    have sq := Real.sq_sqrt (show 0≤ρ from ENNReal.toReal_nonneg)
    have hε : 0≤ε := ENNReal.toReal_nonneg
    have prod := mul_pos (sub_pos.mpr contra) (show 0<ε+Real.sqrt ρ by linarith [Real.sqrt_nonneg ρ])
    have cross := mul_nonneg pos (Real.sqrt_nonneg ρ)
    simp only [div_eq_mul_inv,one_mul] at machine prod cross
    nlinarith
  have probEq : prob (ID.exp p I ID.Attack.direct A) (fun r => r.2.won=true)=((μ.bind f) true).toReal := by
    rw [←keys p I w n e A μ gen]
    unfold prob wins;rw [Split.map_apply_true]
  have H := tsum_mul_le_of_dominated sample (fun s => f s true) (fun s => PMF.coe_le_one _ _)
  simp only [ENNReal.ofReal_one,one_mul,← PMF.bind_apply] at H
  have fin : U₀.bind f true≠⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)
  have diff := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin,ENNReal.ofReal_ne_top⟩) H
  rw [ENNReal.toReal_add fin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal nonneg] at diff
  rw [probEq]
  change _≤δ+1/2^h+Real.sqrt ρ
  change _≤ε+δ at diff
  linarith

theorem finite_bits (p : ID.Params) (I : Impl ID.sig) (w h l r e s : ℕ) [NeZero (l*r)]
    (hlp : l.Prime) (hrp : r.Prime) (apart : l≠r) (hw : l*r<2^w) (tight : 2^w≤2*(l*r))
    (hh : 0<h) (hp : e.Prime) (cop : (Nat.card (U (l*r))).Coprime e)
    (keep : W → W) (hl : ∀ y : U (l*r),Laws p I h (word w y) keep (Good w h e keep y))
    (gen : ID.gen p I=(GQSample.coins w s (l*r)).map (key w e)) (A : Machine 3) :
    prob (ID.exp p I ID.Attack.direct A) (fun x => x.2.won=true) ≤
      (1/2:ℝ)^s+1/2^h+Real.sqrt (((Probability.PMF.uniformOfFintype (U (l*r))).bind (solve p w h (l*r) e A)) true).toReal :=
  actual p I w h (l*r) e (by nlinarith [hlp.two_le,hrp.two_le]) hw hh hp cop keep hl A _ _
    (by positivity) gen (GQSample.sampling_error l r w s hlp hrp apart hw tight)
end Foundations.GQIdentificationGame
