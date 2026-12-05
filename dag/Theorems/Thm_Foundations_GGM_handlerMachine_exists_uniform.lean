import Definitions.Def_Foundations_Impl_GGM_Handler

open SigabaNeo Foundations

/-- Uniform form of `Foundations.GGM.handlerMachine_exists`: closed handler machines of the GGM
reduction (Boneh–Shoup Theorem 4.10) with the constant `c · size^D`, `c`, `D`, `d` chosen before
the parameters, `size = |paramsWord p| + ell + 2^t₁ + 1`.

Open. The existing machine `GGMHM.hmM` (`Def_Foundations_Impl_GGM_HMain`) has the constant
`GGMHM.hmC`, which contains the costs of the lookup-table machines `selM = Glue.randM …`,
`gstepM = Glue.fixM …` and `gfinM = Glue.fixM …`; these are chosen by `Classical.choose` from bare
existence statements (`Glue.exists_fixM`, `Glue.exists_randM`), so no bound on their cost, and hence
on `hmC`, is available. Closing this node needs cost-bounded replacements of these three machines
(e.g. explicit tape programs, as for the other stages of `hmM`). -/
theorem Foundations.GGM.handlerMachine_exists_uniform :
    ∃ c D d : ℕ, ∀ (p : PRG.Params) (ell t1 : ℕ), p.outLen = 2 * p.seedLen →
      GGM.HandlerMachineSpec p ell t1 (c * ((PRG.paramsWord p).length + ell + 2 ^ t1 + 1) ^ D) d := by
  sorry
