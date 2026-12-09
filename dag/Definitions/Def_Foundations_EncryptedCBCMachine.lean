import Definitions.Def_Foundations_EncryptedCBCGame
import Definitions.Def_Foundations_HashComposeMachineBound

/-! # ECBC for clocked word-oracle distinguishers
The outer query compiler uses a supplied clean keyed CBC encoder. The inner
security budget covers all block programs arising from the fixed collision test. -/
namespace Foundations.EncryptedCBCMachine
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision
open HashComposeMachineView HashComposeMachineSwitch HashComposeMachineBound

theorem security {n L : ℕ} {K : Type} [Fintype K] (μ : PMF K) (block : K → Block n → Block n)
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
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  apply (abs_sub_le _ (win c A x (composeLaw μ (fun k => tag (block k)) U)) _).trans
  exact add_le_add (outer_gap μ (fun k => tag (block k)) c d A x B N bits enc length G outer)
    (switch_on_sets μ (fun k => tag (block k)) c A x _ (by positivity) (by
      intro S hs
      have z := EncryptedCBCGame.sets (μ.map block) space δ inner S hs
      unfold prob at z ⊢
      rw [PMF.toOuterMeasure_map_apply] at z
      exact z))

end Foundations.EncryptedCBCMachine
