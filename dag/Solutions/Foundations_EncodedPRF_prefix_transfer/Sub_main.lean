import Definitions.Def_Foundations_EncodedPRF

open Foundations Foundations.EncodedPRF Cslib

theorem solution {M X Y : Type} [Fintype M] [DecidableEq M] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (p : PrefixFreePRF.Params) (e : M ↪ X) (blocks : X ↪ List (List Bool))
    (valid : ∀ m, blocks (e m) ≠ [] ∧ PrefixFreePRF.IsInput p (blocks (e m)))
    (pf : ∀ a b, ¬ PrefixFreePRF.ProperPrefix (blocks (e a)) (blocks (e b)))
    (F : PMF (X → Y)) (D : PMF (Tree M Y)) (Q : ℕ)
    (bound : ∀ a ∈ D.support, ∀ f, (transcript f a).2.length ≤ Q) :
    experiment (D.map (forward e)) F = experiment D (F.map fun g => g ∘ e) ∧
    experiment (D.map (forward e)) (Probability.PMF.uniformOfFintype (X → Y)) =
      experiment D (Probability.PMF.uniformOfFintype (M → Y)) ∧
    ∀ a ∈ (D.map (forward e)).support, ∀ g,
      let qs := (transcript g a).2
      qs.length ≤ Q ∧ (∀ x ∈ qs, blocks x ≠ [] ∧ PrefixFreePRF.IsInput p (blocks x)) ∧
        ∀ x ∈ qs, ∀ y ∈ qs, ¬ PrefixFreePRF.ProperPrefix (blocks x) (blocks y) := by
  refine ⟨forward_real e F D, forward_ideal e D, ?_⟩
  intro a ha g
  obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  simp only [forward_trace, List.length_map]
  refine ⟨bound _ ht _, ?_, ?_⟩
  · intro x hx
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
    exact valid m
  · intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    exact pf a b
