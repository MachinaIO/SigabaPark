import Definitions.Def_Foundations_IDHostSchedule

open SigabaNeo Cslib Turing.MultiTapeTM Foundations Foundations.IDHostSchedule Foundations.IDCompiledCost

/-- Two native invocations with shared private coins and data-dependent splicing of the second challenge bank. -/
theorem solution (i : Arg) (s : Sample i) :
    (scheduler.gate i).M.run (input.word i s)=PMF.pure (encodeTuple [result s (mix s),encodeTuple [result s s.left,input.word i s]]) := by
  exact IDHostSchedule.execution i s
