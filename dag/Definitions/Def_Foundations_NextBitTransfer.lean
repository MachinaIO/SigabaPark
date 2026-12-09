import Definitions.Def_Foundations_NextBitHybrid

/-! Boneh–Shoup Theorem 3.6. Fixing the candidate and uniform suffix yields
bounded prefix machines. Averaging their signed successes incurs no sampling
overhead. The telescoping sum costs one factor of the output length. -/
namespace Foundations.NextBitHybrid
open SigabaNeo Cslib Cslib.Crypto.PRG Cslib.Probability.PMF NextBitSuffix

theorem average {α : Type} [Fintype α] (d : PMF α) (k : α → PMF Bool) (e : ℝ)
    (h : ∀ a, |(k a true).toReal - 1/2| ≤ e) : |(d.bind k true).toReal - 1/2| ≤ e := by
  rw [bind_apply_toReal]
  have H : ∑ a, (d a).toReal*(1/2 : ℝ) = 1/2 := by rw [← Finset.sum_mul,sum_toReal,one_mul]
  rw [← H,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ a, (d a).toReal*e := Finset.sum_le_sum fun a _ => by
      rw [← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg
    _ = e := by rw [← Finset.sum_mul,sum_toReal,one_mul]

def oriented (r b : Bool) := if r then b else !b
theorem orient_abs (μ : PMF Bool) (r : Bool) :
    |((μ.map (oriented r)) true).toReal-1/2| = |(μ true).toReal-1/2| := by
  cases r
  · have h := sum_toReal μ
    simp only [Fintype.sum_bool] at h
    have e : (μ.map (oriented false)) true = μ false := by simp [PMF.map_apply,tsum_bool,oriented]
    rw [e,show (μ false).toReal-1/2 = -((μ true).toReal-1/2) by linarith,abs_neg]
  · simp [oriented]

theorem mixture (p : Foundations.PRG.Params) (G : Gen p) (A : Machine) (i : Fin p.outLen) :
    G.predictionExperiment i (nextBitPredictor (bitTest p A) i) =
      (uniformOfFintype Bool).bind (fun r => (uniformOfFintype (Fin p.outLen → Bool)).bind
        fun z => (win p G A i r z).map (oriented r)) := by
  rw [Generator.predictionExperiment_eq_bind]
  simp only [nextBitPredictor,guessOfDistinguisher,monad_bind_eq_bind,PMF.map_bind,PMF.map_comp]
  rw [PMF.bind_comm]
  congr 1
  funext r
  rw [PMF.bind_comm]
  congr 1
  funext z
  simp only [win,PMF.map_bind,PMF.map_comp]
  congr 1
  funext y
  change (bitTest p A _).map _ = (bitTest p A (hybrid i r z y)).map _
  congr 1
  funext b
  cases r <;> cases b <;> cases y i <;> rfl

theorem secure (p : Foundations.PRG.Params) (im : Impl Foundations.PRG.sig)
    (hf : Foundations.PRG.WellFormed p im) (hu : Foundations.PRG.Unpredictable p im)
    (A : Machine) :
    |A.acceptProb (Foundations.PRG.realInstance p im) - A.acceptProb (Foundations.PRG.idealInstance p)| ≤
      p.outLen * Real.sqrt ((factor p : ℝ)*A.cost/2^p.secBits) := by
  obtain ⟨G,hg⟩ := exists_gen p im hf
  let enc := fun w : Fin p.outLen → Bool => Foundations.PRG.challengeWord p (List.ofFn w)
  have hreal : Foundations.PRG.realInstance p im = G.outputDist.map enc := by
    unfold Foundations.PRG.realInstance Generator.outputDist
    change (((uniformOfFintype (Fin p.seedLen → Bool)).map List.ofFn).bind _) = _
    rw [PMF.bind_map]
    simp [hg _,PMF.map,Function.comp_def,PMF.bind_bind,enc]
  have hideal : Foundations.PRG.idealInstance p = (uniformOfFintype (Fin p.outLen → Bool)).map enc := by
    unfold Foundations.PRG.idealInstance
    change (((uniformOfFintype (Fin p.outLen → Bool)).map List.ofFn).map _) = _
    rw [PMF.map_comp]
    rfl
  rw [hreal,hideal,← FiniteDist.encoded_mass G.outputDist enc A,
    ← FiniteDist.encoded_mass (uniformOfFintype (Fin p.outLen → Bool)) enc A]
  let e := Real.sqrt ((factor p : ℝ)*A.cost/2^p.secBits)
  change G.advantage (bitTest p A) ≤ p.outLen*e
  apply (G.advantage_le_sum_predictionAdvantage _).trans
  calc
    _ ≤ ∑ _i : Fin p.outLen, e := Finset.sum_le_sum fun i _ => by
      unfold Generator.predictionAdvantage
      rw [mixture]
      apply average
      intro r
      apply average
      intro z
      rw [orient_abs]
      obtain ⟨law,cost⟩ := fixed p im G hg A i r z
      have h := hu (machine p i (suffix i r z) A)
      unfold IndistBits at h
      rw [law] at h
      apply (le_of_eq (Real.sqrt_sq_eq_abs _).symm).trans
      apply Real.sqrt_le_sqrt
      apply (le_div_iff₀ (by positivity)).2
      rw [mul_comm]
      exact h.trans (by exact_mod_cast cost)
    _ = _ := by simp

end Foundations.NextBitHybrid
