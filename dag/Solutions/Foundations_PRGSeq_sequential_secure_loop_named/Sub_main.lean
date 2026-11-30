import Definitions.Def_Foundations_Impl_PRGParallel_SequentialLoopMachines

open SigabaNeo Foundations

theorem solution (p : PRG.Params) (m n t secBits' : ℕ)
    (hL : p.outLen = m + p.seedLen) (hn : n ≤ 2 ^ t) (g : Impl PRG.sig) (f : List Bool → List Bool)
    (hf : PRGPar.Computes p g f) (hw : PRG.WellFormed p g) :
    PRGSeq.IsSequential p m n secBits' f (PRGSeq.seqLoopImpl p m n secBits' g) ∧
      PRG.cost (PRGSeq.seqLoopImpl p m n secBits' g) ≤
        PRGSeq.seqLoopC p m n secBits' * PRG.cost g ^ 6 ∧
      PRG.WellFormed (PRGSeq.seqParams p m n secBits') (PRGSeq.seqLoopImpl p m n secBits' g) ∧
      (PRG.Secure p g →
        (2 : ℝ) ^ secBits' * (2 ^ (2 * t) *
          ((PRGSeq.redLoopF p m n secBits' t * PRG.cost g ^ 6 : ℕ) : ℝ)) ≤ 2 ^ p.secBits →
        PRG.Secure (PRGSeq.seqParams p m n secBits') (PRGSeq.seqLoopImpl p m n secBits' g)) := by
  have hfl := PRGPar.length_of_wellFormed hf hw
  have hP := PRGSeq.isSequential_seqLoopImpl p m n secBits' g f hf hL hfl
  refine ⟨hP, PRGSeq.cost_seqLoopImpl_le p m n secBits' g,
    PRGSeq.wellFormed_seq p m n secBits' f hL hfl _ hP, fun hsec hpar => ?_⟩
  exact PRGSeq.secure_of_reductionLaw p m n secBits' t
    (PRGSeq.redLoopF p m n secBits' t * PRG.cost g ^ 6) hn hL g f hf hfl hsec _ hP
    (fun A => ⟨PRGSeq.machBL p m n secBits' t (g.machine PRG.Alg.gen) A,
      PRGSeq.reductionLaw_machBL p m n secBits' t g f hf hL hfl A,
      PRGSeq.cost_machBL_le p m n secBits' t (g.machine PRG.Alg.gen) A⟩) hpar
