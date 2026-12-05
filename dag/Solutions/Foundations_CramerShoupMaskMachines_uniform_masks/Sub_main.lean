import Definitions.Def_Foundations_CramerShoupMaskCertificate

namespace Foundations.CramerShoupMaskMachines
open SigabaNeo Cslib Probability.PMF LinearSigma.Generic Turing.MultiTapeTM

theorem _root_.solution : ∃ K : ℕ, ∀ {q : ℕ} [Fact q.Prime] {G : Type} [Fintype G] [AddCommGroup G]
    [Module (ZMod q) G] (g : G) (hg : Function.Bijective (fun a : Z q => a • g))
    (a b c b' c' ρ ρ' : Z q), c ≠ a*b →
      Certificate K 2 (pair (q:=q) g (a • g) (b • g) (c • g)) ∧
      (c' ≠ a*b' → ρ ≠ ρ' → Certificate K 4 (quad g (a • g) (b • g) (c • g) (b' • g) (c' • g) ρ ρ')) := by
  exact certificate

end Foundations.CramerShoupMaskMachines
