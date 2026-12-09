import Definitions.Def_Foundations_Impl_GGM_Hybrid
import Definitions.Def_Foundations_Impl_GGM_LoopMachines

/-!
# The GGM tree construction is a secure PRF (Boneh–Shoup Theorem 4.10), with machines

Boneh–Shoup (v0.6), Section 4.6, Theorem 4.10 (p. 148). This file combines

* the machine of the tree construction `GGM.ggmImpl` (`Def_Foundations_Impl_GGM_LoopMachines`:
  laws `IsGGM`, well formed, `PRF.cost ≤ ggmC · PRG.cost(g)^6`), and
* the hybrid argument with the bound in bits `GGM.secure_of_reductionLaw`
  (`Def_Foundations_Impl_GGM_Hybrid`),

into the statements of the theorem nodes:

* `secure_of_reduction_machines`: for every `g` computing `f` and well formed, the machine of the
  tree construction has the laws, the cost bound, is well formed, and is secure with `λ'` bits
  **for every reduction** with the law `ReductionLaw` and `cost B ≤ F · (cost A)^e`, when `G` has
  `k` bits and `2^{(e+2) λ' + 2 t₁ + 2} · F ≤ 2^k` (`ℓ ≤ 2^{t₁}`);
* `secure_of_reduction_exists`: the same with the reduction supplied by a hypothesis of the form
  of the open node `Foundations.GGM.reduction_exists` (`cost B ≤ F · (cost g · cost A)^e`).
-/

set_option linter.unusedSectionVars false

namespace Foundations.GGM

open SigabaNeo

/-- **Theorem 4.10 with the machine of `F`, for every reduction.** -/
theorem secure_of_reduction_machines (p : PRG.Params) (ell secBits' t1 : ℕ)
    (hn : p.outLen = 2 * p.seedLen) (hell : ell ≤ 2 ^ t1) :
    ∃ C : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      PRG.WellFormed p g →
      ∃ impl : Impl PRF.sig,
        IsGGM p ell secBits' f impl ∧
        PRF.cost impl ≤ C * PRG.cost g ^ 6 ∧
        PRF.WellFormed (prfParams p ell secBits') impl ∧
        ∀ F e : ℕ, (∀ A : Machine 1, ∃ B : Machine,
            ReductionLaw p ell secBits' t1 (Nat.log 2 A.time + 1) f A B ∧
              B.cost ≤ F * A.cost ^ e) →
          PRG.Secure p g → 2 ^ ((e + 2) * secBits' + 2 * t1 + 2) * F ≤ 2 ^ p.secBits →
          PRF.Secure (prfParams p ell secBits') impl := by
  refine ⟨ggmC p ell secBits', fun g f hf hw => ?_⟩
  have hfl := PRGPar.length_of_wellFormed hf hw
  obtain ⟨h1, h2, h3⟩ := ggmImpl_spec p ell secBits' g f hn hf hfl
  exact ⟨ggmImpl p ell secBits' g, h1, h3, h2, fun F e hred hsec hpar =>
    secure_of_reductionLaw p ell secBits' t1 e F hn hell g f hf hfl hsec _ h1 hred hpar⟩

/-- **Theorem 4.10 with machines**, given reductions of polynomial cost in `cost g · cost A`
(the form of `Foundations.GGM.reduction_exists`). -/
theorem secure_of_reduction_exists (p : PRG.Params) (ell secBits' t1 : ℕ)
    (hn : p.outLen = 2 * p.seedLen) (hell : ell ≤ 2 ^ t1)
    (hred : ∃ F e : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool),
      PRGPar.Computes p g f →
      (∀ s : List Bool, s.length = p.seedLen → (f s).length = p.outLen) →
      ∀ A : Machine 1, ∃ B : Machine,
        ReductionLaw p ell secBits' t1 (Nat.log 2 A.time + 1) f A B ∧
          B.cost ≤ F * (PRG.cost g * A.cost) ^ e) :
    ∃ C F e : ℕ, ∀ (g : Impl PRG.sig) (f : List Bool → List Bool), PRGPar.Computes p g f →
      PRG.WellFormed p g →
      ∃ impl : Impl PRF.sig,
        IsGGM p ell secBits' f impl ∧
        PRF.cost impl ≤ C * PRG.cost g ^ 6 ∧
        PRF.WellFormed (prfParams p ell secBits') impl ∧
        (PRG.Secure p g →
          2 ^ ((e + 2) * secBits' + 2 * t1 + 2) * (F * PRG.cost g ^ e) ≤ 2 ^ p.secBits →
          PRF.Secure (prfParams p ell secBits') impl) := by
  obtain ⟨C, hC⟩ := secure_of_reduction_machines p ell secBits' t1 hn hell
  obtain ⟨F, e, hFe⟩ := hred
  refine ⟨C, F, e, fun g f hf hw => ?_⟩
  obtain ⟨impl, h1, h2, h3, h4⟩ := hC g f hf hw
  refine ⟨impl, h1, h2, h3, fun hsec hpar => h4 (F * PRG.cost g ^ e) e (fun A => ?_) hsec hpar⟩
  obtain ⟨B, hB, hc⟩ := hFe g f hf (PRGPar.length_of_wellFormed hf hw) A
  exact ⟨B, hB, hc.trans (le_of_eq (by ring))⟩

end Foundations.GGM
