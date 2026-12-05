import Definitions.Def_Foundations_EncryptedCBCMachine

open Foundations
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision
open HashComposeMachineView HashComposeMachineSwitch HashComposeMachineBound
open Foundations.EncryptedCBCMachine

theorem solution {n L : ℕ} {K : Type} [Fintype K] (μ : PMF K) (block : K → Block n → Block n)
    (G : PMF (Block n → Block n)) (c : Codec (Input n L) (Block n))
    (d : Codec (Block n) (Block n)) (A : Machine 1) (x : List Bool) (B N bits : ℕ)
    (enc : Encoder c d (fun k => tag (block k)) A.time B) (length : ∀ z y, (d.encodeReply z y).length ≤ N)
    (space : L*A.time < 2^n) (δ : ℝ) (hn : 0 ≤ δ)
    (inner : ∀ a : Tree (Block n) (Block n), (∀ g, (transcript g a).2.length ≤ (L+1)*A.time) →
      |prob (experiment (PMF.pure a) (μ.map block)) (·=true) - prob (experiment (PMF.pure a)
        (Probability.PMF.uniformOfFintype (Block n → Block n))) (·=true)| ≤ δ)
    (outer : ∀ R : Machine 1, IndistBits bits R.cost (win d R x G)
      (win d R x (Probability.PMF.uniformOfFintype (Block n → Block n)))) :
    |win c A x (composeLaw μ (fun k => tag (block k)) G) - win c A x (Probability.PMF.uniformOfFintype (Input n L → Block n))| ≤
      Real.sqrt ((budget enc N * A.cost : ℕ)/(2:ℝ)^bits) + (δ + (A.time:ℝ)^2*((L+1:ℕ):ℝ)^2/2^n +
        (A.time.choose 2 : ℝ)/2^n) := by
  exact Foundations.EncryptedCBCMachine.security μ block G c d A x B N bits enc length space δ hn inner outer
