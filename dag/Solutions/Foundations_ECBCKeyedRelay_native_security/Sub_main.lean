import Definitions.Def_Foundations_ECBCKeyedRelay

open Foundations
open SigabaNeo Cslib Crypto PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision EncodedPRF
open HashComposeMachineView HashComposeMachineSwitch KeyedMachineCompose
open WordHashEncoder (Domain source target)
open CBCKeyedBlocks (lengths input family)
open Foundations.ECBCKeyedRelay

theorem solution {Y : Type} [Fintype Y] [Nonempty Y] (p : Cipher.Params) (c : BlockCipher.Params) (L : ℕ)
    (G : Machine) (hn : 0<c.blockLen) (b : BitString c.keyLen → Block c.blockLen → Block c.blockLen)
    (hf : BlockLaw c G b) (out : Y ↪ W) (A : Machine 1) (x : W) (N bits : ℕ) (sz : ∀ y,(out y).length ≤ N)
    (μ : PMF (BitString c.keyLen)) (F : PMF (Relay.WordLe c.blockLen → Y)) (space : L*A.time < 2^c.blockLen)
    (δ : ℝ) (nonneg : 0 ≤ δ)
    (inner : ∀ a : Tree (Block c.blockLen) (Block c.blockLen), (∀ g,(transcript g a).2.length ≤ (L+1)*A.time) →
      |prob (experiment (PMF.pure a) (μ.map b)) (·=true) - prob (experiment (PMF.pure a)
        (Probability.PMF.uniformOfFintype (Block c.blockLen → Block c.blockLen))) (·=true)| ≤ δ)
    (prf : ∀ R : Machine 1, IndistBits bits R.cost (win (target c.blockLen out) R x F)
      (win (target c.blockLen out) R x (Probability.PMF.uniformOfFintype (Relay.WordLe c.blockLen → Y)))) :
    let lens := lengths c.blockLen L
    let C := source lens out
    |win C A x (composeLaw μ (family hn b) F) - win C A x (Probability.PMF.uniformOfFintype (Domain lens → Y))| ≤
      Real.sqrt ((budget (encoder p c L A.time G hn b hf out) N * A.cost : ℕ)/(2:ℝ)^bits) +
      (δ + (A.time:ℝ)^2*((L+1:ℕ):ℝ)^2/(2*2^c.blockLen) + (A.time.choose 2 : ℝ)/2^c.blockLen) := by
  exact Foundations.ECBCKeyedRelay.security p c L G hn b hf out A x N bits sz μ F space δ nonneg inner prf
