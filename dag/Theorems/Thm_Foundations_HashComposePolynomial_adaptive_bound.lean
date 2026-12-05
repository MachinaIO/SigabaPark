import Definitions.Def_Foundations_HashComposePolynomial

open Foundations SigabaNeo Cslib Foundations.EncodedPRF Foundations.HashComposeTrace Foundations.HashPairBudget Foundations.HashComposePolynomial

theorem Foundations.HashComposePolynomial.adaptive_bound {M Y : Type} [Fintype M] [DecidableEq M] [Fintype Y] [Nonempty Y]
    (K ℓ : ℕ) (prime : (2^K-1).Prime) (e : M ↪ List Bool)
    (valid : ∀ m, UHF.IsMsg (PolyHash.msgLens K ℓ) (e m)) (a : Tree M Y)
    (F : PMF (Relay.WordLe K → Y)) (Q : ℕ) (depth : ∀ f, (record f a).2.length ≤ Q) :
    let μ := uniformWord K
    let h := fun k m => digest K k (e m)
    let win := fun G => prob (μ.bind fun k => PMF.map (fun g => (transcript (g ∘ h k) a).1) G) (·=true)
    let ideal := prob ((Probability.PMF.uniformOfFintype (M → Y)).map fun f => (transcript f a).1) (·=true)
    let U := Probability.PMF.uniformOfFintype (Relay.WordLe K → Y)
    UHF.cost (PolyUHF.uhfImpl K ℓ) ≤ PolyUHF.N false (PolyUHF.uhfParams K ℓ) (ℓ*(K-1)) ∧
    (∀ k m, k.length = K → UHF.hash (PolyUHF.uhfImpl K ℓ) (UHF.boundParamsWord (PolyUHF.uhfParams K ℓ))
      k (e m) = PMF.pure (h k m).val) ∧
    |win F - ideal| ≤ |win F - win U| + (Q.choose 2 : ℝ)*((ℓ+1:ℝ)/2^K) := by
  sorry
