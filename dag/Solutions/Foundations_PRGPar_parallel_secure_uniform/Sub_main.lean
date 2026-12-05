import Definitions.Def_Foundations_PRGPar_Uniform

open SigabaNeo Foundations

theorem solution :
    ∃ K D : ℕ, ∀ (p : PRG.Params) (n t secBits' : ℕ),
      n ≤ 2 ^ t → ∀ (g : Impl PRG.sig) (f : List Bool → List Bool),
      PRGPar.Computes p g f → PRG.WellFormed p g →
      ∃ impl : Impl PRG.sig, PRGPar.IsParallel p n secBits' f impl ∧
        PRG.cost impl ≤ K * (p.seedLen + p.outLen + p.secBits + n + t + secBits' + 1) ^ D * PRG.cost g ^ 6 ∧
        PRG.WellFormed (PRGPar.parParams p n secBits') impl ∧
        (PRG.Secure p g →
          (2 : ℝ) ^ secBits' * (2 ^ (2 * t) *
            ((K * (p.seedLen + p.outLen + p.secBits + n + t + secBits' + 1) ^ D * PRG.cost g ^ 6 : ℕ) : ℝ)) ≤ 2 ^ p.secBits →
          PRG.Secure (PRGPar.parParams p n secBits') impl) := by
  obtain ⟨K,D,h⟩ := PRGParP.costs_uniform
  refine ⟨K,D,fun p n t sb hn g f hf hw => ?_⟩
  have hfl := PRGPar.length_of_wellFormed hf hw
  have hg := PRGParP.isParallel_implP p n sb g f hf hfl
  have H := h p n sb t
  have hgCost := (PRGParP.factor_costs p n sb t g (g.machine PRG.Alg.gen)).1
  refine ⟨_,hg,hgCost.trans (Nat.mul_le_mul_right _ H),PRGPar.wellFormed_par p n sb f hfl _ hg,?_⟩
  intro hsec hbudget
  apply PRGPar.secure_of_reductionLaw p n sb t _ hn g f hf hfl hsec _ hg _ hbudget
  intro A
  refine ⟨_,PRGParP.reductionLaw_advM p n sb t g f hn hf hfl A,?_⟩
  exact (PRGParP.factor_costs p n sb t g A).2.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ H))
