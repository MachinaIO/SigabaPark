import Definitions.Def_Foundations_Impl_PRGParallel_SequentialLoopMachines

open SigabaNeo Foundations

/-- **Theorem 3.3 with the loop machines and a named loss factor.** Unlike
`Foundations.PRGSeq.sequential_secure_loop` (`∃ C F` chosen after `p`, `m`, `n`, `t`, `λ'`, which
allows `F := 2^p.secBits` and makes the security clause vacuous), nothing is existentially chosen:
the composition is the named `PRGSeq.seqLoopImpl`, its cost factor `PRGSeq.seqLoopC p m n λ'`, the
loss `PRGSeq.redLoopF p m n λ' t` (`Def_Foundations_Impl_PRGParallel_SequentialLoopMachines`).
These are fixed functions of the parameters; no polynomial bound on them is claimed (the glue
machines are `fixM`/`randM` tables whose cost is not bounded explicitly), so this is an explicit,
not a uniform, statement. -/
theorem Foundations.PRGSeq.sequential_secure_loop_named (p : PRG.Params) (m n t secBits' : ℕ)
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
  sorry
