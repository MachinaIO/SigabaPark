import Definitions.Def_LatticeAttack_Research_Wall1_CoefficientRebasis

/-! Basis permutations for different underlying sets have disjoint encodings. -/
set_option autoImplicit false
noncomputable section
namespace SigabaNeo.Wall1.SlackMomentCertificate
open Finset AffineCoefficientPartition RawPrefixOccupancy CenteredPrefixOccupancy
open scoped Classical

theorem exchangeEmbedding_map {h r : ℕ} (a : Fin r ↪ Fin h) (i : Fin h)
    (hi : i ∉ Set.range a) (j : Fin r) :
    univ.map (exchangeEmbedding a i hi j) = exchangedBasisSet a i j := by
  ext v
  simp only [mem_map, mem_univ, true_and, exchangedBasisSet, mem_insert, mem_erase]
  constructor
  · rintro ⟨k, hk⟩
    change Function.update (fun k ↦ a k) j i k = v at hk
    by_cases H : k = j
    · subst k
      left
      simpa using hk.symm
    · right
      have he : a k = v := by simpa [H] using hk
      exact ⟨fun hv ↦ H (a.injective (he.trans hv)), ⟨k, he⟩⟩
  · rintro (H | ⟨H, k, hk⟩)
    · refine ⟨j, ?_⟩
      change Function.update (fun k ↦ a k) j i j = v
      simpa using H.symm
    · have hkj : k ≠ j := by intro e; subst k; exact H hk.symm
      refine ⟨k, ?_⟩
      change Function.update (fun k ↦ a k) j i k = v
      simpa [hkj] using hk

theorem permuteEncoding_map {h r : ℕ} (p : CoefficientEncoding h r)
    (σ : Equiv.Perm (Fin r)) :
    univ.map (permuteEncoding p σ).1 = univ.map p.1 := by
  ext v
  simp only [mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨σ k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨σ.symm k, by simpa [permuteEncoding] using hk⟩

/-- Distinct basis sets separate all permutation orbits of encodings. -/
theorem encoding_orbits_injective {h r : ℕ} {I : Type*}
    (p : I → CoefficientEncoding h r)
    (hp : Function.Injective (fun i ↦ univ.map (p i).1)) :
    Function.Injective (fun x : I × Equiv.Perm (Fin r) ↦ permuteEncoding (p x.1) x.2) := by
  intro x y H
  have hs := congrArg (fun q : CoefficientEncoding h r ↦ univ.map q.1) H
  simp only [permuteEncoding_map] at hs
  have hi := hp hs
  rcases x with ⟨i, σ⟩
  rcases y with ⟨j, τ⟩
  dsimp at hi
  subst j
  exact Prod.ext rfl (permuteEncoding_injective (p i) H)

/-- A family of reconstructed basis sets supplies its cardinality times r! encodings. -/
theorem reconstruction_encoding_count_ge_orbits {h r : ℕ} {I : Type*} [Fintype I]
    (p : I → CoefficientEncoding h r)
    (hs : Function.Injective (fun i ↦ univ.map (p i).1))
    (hp : ∀ i, p i ∈ admissibleEncodings h r)
    (e : OrderedFiberTuples.orderedTuples (centeredBall 119 slackRadius) h)
    (he : ∀ i, reconstructs (p i).1 (p i).2 e) :
    Fintype.card I * r.factorial ≤ ((admissibleEncodings h r).filter
      (fun q ↦ reconstructs q.1 q.2 e)).card := by
  let f (x : I × Equiv.Perm (Fin r)) :
      (admissibleEncodings h r).filter (fun q ↦ reconstructs q.1 q.2 e) :=
    ⟨permuteEncoding (p x.1) x.2, mem_filter.mpr
      ⟨permuteEncoding_mem _ (hp _) _, permuteEncoding_reconstructs _ e (he _) _⟩⟩
  have hf : Function.Injective f := fun _ _ H ↦
    encoding_orbits_injective p hs (congrArg Subtype.val H)
  simpa only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_coe]
    using Fintype.card_le_of_injective f hf

end SigabaNeo.Wall1.SlackMomentCertificate
#print axioms SigabaNeo.Wall1.SlackMomentCertificate.reconstruction_encoding_count_ge_orbits
