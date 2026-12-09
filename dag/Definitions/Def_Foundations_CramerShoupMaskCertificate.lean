import Definitions.Def_Foundations_CramerShoupMaskMachines

/-! # Uniform machine certificates for both Cramer–Shoup masking lemmas -/
namespace Foundations.CramerShoupMaskMachines
open SigabaNeo Cslib Probability.PMF LinearSigma.Generic Turing.MultiTapeTM
def Certificate {q : ℕ} [NeZero q] {G : Type} [Fintype G] [Nonempty G] (K k : ℕ)
    (f : (Fin k → Z q) → (Fin k → G)) :=
  ∀ (t cap : ℕ) (E : Machine) (input : Word) (read : Word → Fin k → G),
    (frame []++input).length ≤ cap →
    (∀ w : Word,w.length=t*k → (E.run (frame w++input)).map read =
      PMF.pure (f (LinearSigma.unpack q t k w))) →
    let M := SigmaVectorContinuation.machine k t cap E
    M.cost ≤ K*(cap+1)*(t*k+1)^4*E.cost ∧
    dist ((M.run (frame []++input)).map read) (uniformOfFintype _) ≤ k*(((2^t%q:ℕ):ℝ)/(2:ℝ)^t)

theorem certificate : ∃ K : ℕ, ∀ {q : ℕ} [Fact q.Prime] {G : Type} [Fintype G] [AddCommGroup G]
    [Module (ZMod q) G] (g : G) (hg : Function.Bijective (fun a : Z q => a • g))
    (a b c b' c' ρ ρ' : Z q), c ≠ a*b →
      Certificate K 2 (pair (q:=q) g (a • g) (b • g) (c • g)) ∧
      (c' ≠ a*b' → ρ ≠ ρ' → Certificate K 4 (quad g (a • g) (b • g) (c • g) (b' • g) (c' • g) ρ ρ')) := by
  obtain ⟨K,price⟩ := SigmaVectorContinuation.uniform_cost
  refine ⟨K,?_⟩
  intro q _ G _ _ _ g hg a b c b' c' ρ ρ' invalid
  constructor
  · intro t cap E input read h law
    exact ⟨price .., sampled _ (pair_uniform g hg a b c invalid) _ _ _ _ h read law⟩
  · intro bad diff t cap E input read h law
    exact ⟨price .., sampled _ (quad_uniform g hg a b c b' c' ρ ρ' invalid bad diff) _ _ _ _ h read law⟩
end Foundations.CramerShoupMaskMachines
