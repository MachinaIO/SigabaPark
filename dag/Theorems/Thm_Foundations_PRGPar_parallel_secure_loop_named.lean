import Definitions.Def_Foundations_Impl_PRGParallel_LoopMachines

open SigabaNeo Foundations

/-- **Theorem 3.2 with the loop machines and a named loss factor.** Unlike
`Foundations.PRGPar.parallel_secure_loop` (`∃ C F` chosen after `p`, `n`, `t`, `λ'`, which allows
`F := 2^p.secBits` and makes the security clause vacuous), nothing is existentially chosen here:
the composition is the named `PRGPar.parLoopImpl`, its cost factor the named
`PRGPar.parLoopC p n λ'`, and the loss the named `PRGPar.redLoopF p n λ' t`
(`Def_Foundations_Impl_PRGParallel_LoopMachines`). These factors are fixed functions of the
parameters (the costs of the fixed glue machines and of the loop kit); no polynomial bound on
them in the parameters is claimed (the glue machines are `fixM`/`randM` tables whose cost is not
bounded explicitly), so this is an explicit, not a uniform, statement. -/
theorem Foundations.PRGPar.parallel_secure_loop_named (p : PRG.Params) (n t secBits' : ℕ)
    (hn : n ≤ 2 ^ t) (g : Impl PRG.sig) (f : List Bool → List Bool)
    (hf : PRGPar.Computes p g f) (hw : PRG.WellFormed p g) :
    PRGPar.IsParallel p n secBits' f (PRGPar.parLoopImpl p n secBits' g) ∧
      PRG.cost (PRGPar.parLoopImpl p n secBits' g) ≤
        PRGPar.parLoopC p n secBits' * PRG.cost g ^ 6 ∧
      PRG.WellFormed (PRGPar.parParams p n secBits') (PRGPar.parLoopImpl p n secBits' g) ∧
      (PRG.Secure p g →
        (2 : ℝ) ^ secBits' * (2 ^ (2 * t) *
          ((PRGPar.redLoopF p n secBits' t * PRG.cost g ^ 6 : ℕ) : ℝ)) ≤ 2 ^ p.secBits →
        PRG.Secure (PRGPar.parParams p n secBits') (PRGPar.parLoopImpl p n secBits' g)) := by
  sorry
