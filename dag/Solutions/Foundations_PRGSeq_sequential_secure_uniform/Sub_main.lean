import Definitions.Def_Foundations_PRGSeq_Uniform

open SigabaNeo Foundations

theorem solution :
    ∃ K D : ℕ, ∀ (p : PRG.Params) (m n t secBits' : ℕ),
      p.outLen = m + p.seedLen → n ≤ 2 ^ t → ∀ (g : Impl PRG.sig) (f : List Bool → List Bool),
      PRGPar.Computes p g f → PRG.WellFormed p g →
      ∃ impl : Impl PRG.sig, PRGSeq.IsSequential p m n secBits' f impl ∧
        PRG.cost impl ≤ K * (p.seedLen + p.outLen + p.secBits + m + n + t + secBits' + 1) ^ D * PRG.cost g ^ 6 ∧
        PRG.WellFormed (PRGSeq.seqParams p m n secBits') impl ∧
        (PRG.Secure p g →
          (2 : ℝ) ^ secBits' * (2 ^ (2 * t) *
            ((K * (p.seedLen + p.outLen + p.secBits + m + n + t + secBits' + 1) ^ D * PRG.cost g ^ 6 : ℕ) : ℝ)) ≤ 2 ^ p.secBits →
          PRG.Secure (PRGSeq.seqParams p m n secBits') impl) := by
  obtain ⟨K,D,h⟩ := PRGSeqP.costs_uniform
  refine ⟨K,D,fun p m n t sb hL hn g f hf hw => ?_⟩
  have hfl := PRGPar.length_of_wellFormed hf hw
  have hg := PRGSeqP.isSequential_seqLoopImplP p m n sb g f hf hL hfl
  obtain ⟨hc,hr⟩ := PRGSeqP.factors_le p m n sb t
  have H := h p m n sb t
  refine ⟨_,hg,(PRGSeqP.cost_seqLoopImplP_le p m n sb g).trans
    (Nat.mul_le_mul_right _ (hc.trans H)),PRGSeq.wellFormed_seq p m n sb f hL hfl _ hg,?_⟩
  intro hsec hbudget
  apply PRGSeq.secure_of_reductionLaw p m n sb t _ hn hL g f hf hfl hsec _ hg _ hbudget
  intro A
  refine ⟨_,PRGSeqP.reductionLaw_machBLP p m n sb t g f hn hf hL hfl A,?_⟩
  exact (PRGSeqP.cost_machBLP_le p m n sb t _ A).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hr.trans H)))
