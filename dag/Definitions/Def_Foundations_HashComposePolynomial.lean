import Definitions.Def_Foundations_HashComposeSecurity
import Definitions.Def_Foundations_Impl_PolyUHF

/-! # Polynomial hashing before a pseudorandom function
The Mersenne-prime implementation accepts up to ℓ blocks of K−1 bits. -/
namespace Foundations.HashComposePolynomial
open SigabaNeo Cslib EncodedPRF HashComposeTrace

def digest (K : ℕ) (k m : List Bool) : Relay.WordLe K :=
  ⟨PolyHash.hashW K k m, (SigabaNeo.Lattices.Algo.length_encM _ _).le⟩

theorem compose {M Y : Type} [Fintype M] [DecidableEq M] [Fintype Y] [Nonempty Y]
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
  classical
  letI : Fact (2^K-1).Prime := ⟨prime⟩
  have hK := PolyUHF.two_le_of_prime prime
  refine ⟨?_,fun k m hk => PolyUHF.hash_uhf K ℓ hK k (e m) hk (valid m),?_⟩
  · rw [PolyUHF.uhfImpl,PolyUHF.cost_impl]
  apply HashComposeSecurity.bound _ _ _ _ _ _ (by positivity) _ depth
  intro x y hne
  let P := fun k => PolyHash.hashW K k (e x) = PolyHash.hashW K k (e y)
  have h := PolyHash.prob_map_uniform_le K (fun k => decide (P k)) (ℓ+1) (by
    simpa [P] using PolyHash.card_hashW_collision_le hK (valid x) (valid y) (fun he => hne (e.injective he)))
  unfold prob at h ⊢
  rw [PMF.toOuterMeasure_map_apply] at h
  have heq (k : List Bool) : digest K k (e x) = digest K k (e y) ↔ P k :=
    ⟨fun eq => congrArg Subtype.val eq, fun eq => Subtype.ext eq⟩
  simp only [heq]
  simpa [Set.preimage,P] using h

end Foundations.HashComposePolynomial
