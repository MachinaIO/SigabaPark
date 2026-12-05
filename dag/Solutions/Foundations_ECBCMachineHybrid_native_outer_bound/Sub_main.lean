import Definitions.Def_Foundations_ECBCMachineHybrid

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision
open HashComposeMachineView HashComposeMachineSwitch KeyedMachineCompose
open Foundations.ECBCMachineHybrid

theorem solution {K Y : Type} [Fintype K] [Fintype Y] [Nonempty Y] {n L : ℕ}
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
  exact Foundations.ECBCMachineHybrid.security μ f G c d A x B R bits e size outer space δ hn inner
