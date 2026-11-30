import Definitions.Def_Foundations_OkamotoClosedKey
import Definitions.Def_Foundations_SigmaCoinDenominator
import CslibFrontier.Probability.StatisticalDistance.UniformMod

/-! Statistical loss of generating both representation coordinates on tape.
The bound remains valid after any randomized test of the whole key packet. -/
namespace Foundations.OkamotoClosedKey
open SigabaNeo Cslib Cslib.Probability.PMF DLog Okamoto

theorem loss (P : ZpParams) (t : ℕ) (hv : P.Valid) (h : ZMod P.q) {Y : Type} [Fintype Y]
    (test : List Bool → PMF Y) :
    letI := Schnorr.fact_q hv
    let U := uniformOfFintype (ZMod P.q)
    let packet := fun a b => encodeTuple [(model P hv h).vword ((model P hv h).linear 0 (a,b)),(model P hv h).xword (a,b)]
    dist (((keygen P t).run (P.elt h.val)).bind test) (U.bind fun a => U.bind fun b => test (packet a b)) ≤
      2*((2^t%P.q : ℕ):ℝ)/(2^t : ℕ) := by
  letI := Schnorr.fact_q hv
  intro U packet
  let D := LinearSigma.draw P.q t
  let f := fun a b => test (packet a b)
  let e : ℝ := ((2^t%P.q : ℕ):ℝ)/(2^t : ℕ)
  have one : dist D U≤e := dist_map_natCast_uniformOfFintype_le (2^t) P.q
  rw [law P t hv h,PMF.bind_map,Okamoto.drawPair,PMF.bind_bind]
  simp only [PMF.bind_map,Function.comp_apply]
  change dist (D.bind fun a => D.bind fun b => f a b) (U.bind fun a => U.bind fun b => f a b) ≤ _
  have l : dist (D.bind fun a => D.bind fun b => f a b) (U.bind fun a => D.bind fun b => f a b) ≤ e :=
    (dist_bind_le ..).trans one
  have r : dist (U.bind fun a => D.bind fun b => f a b) (U.bind fun a => U.bind fun b => f a b) ≤ e := by
    rw [PMF.bind_comm U D f,PMF.bind_comm U U f]
    exact (dist_bind_le ..).trans one
  exact (dist_triangle _ _ _).trans ((add_le_add l r).trans_eq (by dsimp [e];ring))

/-- An exact ideal scalar marginal would force the prime subgroup order to divide two. -/
theorem no_exact_odd (P : ZpParams) (hv : P.Valid) (large : 2<P.q) (M : Machine) (input : List Bool)
    (read : List Bool → ZMod P.q) :
    letI := Schnorr.fact_q hv
    (M.run input).map read ≠ uniformOfFintype (ZMod P.q) := by
  letI := Schnorr.fact_q hv
  intro eq
  have div := SigmaCoinDenominator.divisor M input read eq
  rw [ZMod.card] at div
  have prime : Nat.Prime P.q := Fact.out
  exact (Nat.not_dvd_of_pos_of_lt (by decide) large) (prime.dvd_of_dvd_pow div)

end Foundations.OkamotoClosedKey
