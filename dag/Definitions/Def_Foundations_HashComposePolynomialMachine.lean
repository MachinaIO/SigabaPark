import Definitions.Def_Foundations_HashComposeMachineBound
import Definitions.Def_Foundations_HashComposePolynomial

/-! # Clocked distinguishers for a polynomial hash followed by a PRF
The inner family is the Mersenne-prime polynomial hash. A tape certificate for
the encoded hash request determines the cost of the outer PRF reduction. -/
namespace Foundations.HashComposePolynomialMachine
open SigabaNeo Cslib HashComposeMachineBound HashComposeMachineView HashComposeMachineSwitch

abbrev Key (K : ℕ) := Fin K → Bool
def family {M : Type} (K : ℕ) (e : M → List Bool) (k : Key K) (m : M) :=
  HashComposePolynomial.digest K (PRF.funWord k) (e m)

theorem pair {M : Type} (K ℓ : ℕ) (prime : (2^K-1).Prime) (e : M ↪ List Bool)
    (valid : ∀ m, UHF.IsMsg (PolyHash.msgLens K ℓ) (e m)) (x y : M) (hne : x≠y) :
    prob (Probability.PMF.uniformOfFintype (Key K)) (fun k => family K e k x = family K e k y) ≤ (ℓ+1:ℝ)/2^K := by
  classical
  letI : Fact (2^K-1).Prime := ⟨prime⟩
  have hK := PolyUHF.two_le_of_prime prime
  let P := fun k => PolyHash.hashW K k (e x) = PolyHash.hashW K k (e y)
  have h := PolyHash.prob_map_uniform_le K (fun k => decide (P k)) (ℓ+1) (by
    simpa [P] using PolyHash.card_hashW_collision_le hK (valid x) (valid y) (fun he => hne (e.injective he)))
  have same (k : Key K) : family K e k x = family K e k y ↔ P (PRF.funWord k) :=
    ⟨fun eq => congrArg Subtype.val eq,fun eq => Subtype.ext eq⟩
  unfold prob at h ⊢
  change ((((Probability.PMF.uniformOfFintype (Key K)).map PRF.funWord).map _).toOuterMeasure _).toReal ≤ _ at h
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply] at h
  simpa [same,Set.preimage,P] using h

theorem security {M Y : Type} [Fintype M] [DecidableEq M] [Fintype Y] [Nonempty Y]
    (K ℓ : ℕ) (prime : (2^K-1).Prime) (e : M ↪ List Bool) (valid : ∀ m, UHF.IsMsg (PolyHash.msgLens K ℓ) (e m))
    (c : Codec M Y) (d : Codec (Relay.WordLe K) Y) (A : Machine 1) (x : W)
    (B L bits : ℕ) (enc : Encoder c d (family K e) A.time B)
    (sz : ∀ z y, (d.encodeReply z y).length ≤ L) (F : PMF (Relay.WordLe K → Y))
    (prf : ∀ R : Machine 1, IndistBits bits R.cost (win d R x F)
      (win d R x (Probability.PMF.uniformOfFintype (Relay.WordLe K → Y)))) :
    |win c A x (composeLaw (Probability.PMF.uniformOfFintype (Key K)) (family K e) F) -
      win c A x (Probability.PMF.uniformOfFintype (M → Y))| ≤
    Real.sqrt ((budget enc L * A.cost : ℕ)/(2:ℝ)^bits) + (A.time.choose 2 : ℝ)*((ℓ+1:ℝ)/2^K) := by
  exact HashComposeMachineBound.security _ _ c d A x B L bits enc sz F prf _ (by positivity) (pair K ℓ prime e valid)

end Foundations.HashComposePolynomialMachine
