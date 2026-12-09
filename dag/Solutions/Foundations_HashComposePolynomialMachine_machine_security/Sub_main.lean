import Definitions.Def_Foundations_HashComposePolynomialMachine

open Foundations
open SigabaNeo Cslib HashComposeMachineBound HashComposeMachineView HashComposeMachineSwitch
open Foundations.HashComposePolynomialMachine

theorem solution {M Y : Type} [Fintype M] [DecidableEq M] [Fintype Y] [Nonempty Y]
    (K ℓ : ℕ) (prime : (2^K-1).Prime) (e : M ↪ List Bool) (valid : ∀ m, UHF.IsMsg (PolyHash.msgLens K ℓ) (e m))
    (c : Codec M Y) (d : Codec (Relay.WordLe K) Y) (A : Machine 1) (x : W)
    (B L bits : ℕ) (enc : Encoder c d (family K e) A.time B)
    (sz : ∀ z y, (d.encodeReply z y).length ≤ L) (F : PMF (Relay.WordLe K → Y))
    (prf : ∀ R : Machine 1, IndistBits bits R.cost (win d R x F)
      (win d R x (Probability.PMF.uniformOfFintype (Relay.WordLe K → Y)))) :
    |win c A x (composeLaw (Probability.PMF.uniformOfFintype (Key K)) (family K e) F) -
      win c A x (Probability.PMF.uniformOfFintype (M → Y))| ≤
    Real.sqrt ((budget enc L * A.cost : ℕ)/(2:ℝ)^bits) + (A.time.choose 2 : ℝ)*((ℓ+1:ℝ)/2^K) := by
  exact Foundations.HashComposePolynomialMachine.security K ℓ prime e valid c d A x B L bits enc sz F prf
