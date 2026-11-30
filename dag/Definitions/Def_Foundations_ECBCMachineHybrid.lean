import Definitions.Def_Foundations_ECBCSharp
import Definitions.Def_Foundations_KeyedMachineCompose

/-! # ECBC with a clocked outer block-function distinguisher (Theorem 6.6)
The inner collision test uses at most (L+1)Q block queries. The outer test
is compiled from the supplied deterministic keyed CBC encoding machine. -/
namespace Foundations.ECBCMachineHybrid
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision
open HashComposeMachineView HashComposeMachineSwitch KeyedMachineCompose

theorem security {K Y : Type} [Fintype K] [Fintype Y] [Nonempty Y] {n L : ℕ}
    (μ : PMF K) (f : K → Block n → Block n) (G : PMF (Block n → Y))
    (c : Codec (Input n L) Y) (d : Codec (Block n) Y)
    (A : Machine 1) (x : W) (B R bits : ℕ)
    (e : Encoder c d (fun k => tag (f k)) A.time B)
    (size : ∀ z y,(d.encodeReply z y).length ≤ R)
    (outer : ∀ C : Machine 1,IndistBits bits C.cost (win d C x G)
      (win d C x (Probability.PMF.uniformOfFintype (Block n → Y))))
    (space : L*A.time<2^n) (δ : ℝ) (hn : 0≤δ)
    (inner : ∀ a : Tree (Block n) (Block n),(∀ g,(transcript g a).2.length≤(L+1)*A.time) →
      |prob (experiment (PMF.pure a) (μ.map f)) (·=true) - prob (experiment (PMF.pure a)
        (Probability.PMF.uniformOfFintype (Block n → Block n))) (·=true)|≤δ) :
    |win c A x (composeLaw μ (fun k => tag (f k)) G) -
      win c A x (Probability.PMF.uniformOfFintype (Input n L → Y))| ≤
      Real.sqrt ((budget e R*A.cost : ℕ)/(2:ℝ)^bits) +
        (δ+(A.time:ℝ)^2*((L+1:ℕ):ℝ)^2/(2*2^n)+(A.time.choose 2:ℝ)/2^n) := by
  let U := Probability.PMF.uniformOfFintype (Block n → Y)
  apply (abs_sub_le _ (win c A x (composeLaw μ (fun k => tag (f k)) U)) _).trans
  apply add_le_add (outer_gap μ _ c d A x B R bits e size G outer)
  apply switch_on_sets _ _ _ _ _ _ (by positivity)
  intro S hS
  have h := ECBCSharp.sets (μ.map f) space δ inner S hS
  unfold prob at h ⊢
  rw [PMF.toOuterMeasure_map_apply] at h
  exact h
end Foundations.ECBCMachineHybrid
