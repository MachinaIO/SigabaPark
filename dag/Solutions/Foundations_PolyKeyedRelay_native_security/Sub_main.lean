import Definitions.Def_Foundations_PolyKeyedRelay

open Foundations
open SigabaNeo Cslib KeyedMachineCompose HashComposeMachineView HashComposeMachineSwitch
open WordHashEncoder (Domain source target)
open HashComposePolynomialMachine (Key family)
open Foundations.PolyKeyedRelay

theorem solution {Y : Type} [Fintype Y] [Nonempty Y] (K l : ℕ) (prime : (2^K-1).Prime) (out : Y ↪ W)
    (A : Machine 1) (x : W) (L bits : ℕ) (sz : ∀ y,(out y).length ≤ L) (F : PMF (Relay.WordLe K → Y))
    (prf : ∀ R : Machine 1, IndistBits bits R.cost (win (target K out) R x F)
      (win (target K out) R x (Probability.PMF.uniformOfFintype (Relay.WordLe K → Y)))) :
    let lens := PolyHash.msgLens K l
    let c := source lens out
    let μ := Probability.PMF.uniformOfFintype (Key K)
    |win c A x (composeLaw μ (family K (embed K l)) F) - win c A x (Probability.PMF.uniformOfFintype (Domain lens → Y))| ≤
      Real.sqrt ((budget (encoder K l A.time prime out) L * A.cost : ℕ)/(2:ℝ)^bits) +
      (A.time.choose 2 : ℝ)*((l+1:ℝ)/2^K) := by
  exact Foundations.PolyKeyedRelay.security K l prime out A x L bits sz F prf
