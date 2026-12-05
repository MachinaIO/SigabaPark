import Definitions.Def_Foundations_IDVerifiedTransition

open SigabaNeo Cslib Foundations Foundations.IDVerifiedTransition Foundations.IDCheckedRegisters

/-- Stateful register installation with native verification -/
theorem Foundations.IDVerifiedTransition.complete_step (i : Arg) (ch : Fin 4) (v : Data i) :
    ((install ch).gate i).M.run (input.word i v)=PMF.pure
      (let a := IDSessionResume.next v.good ch v.q v.s (challenge v.recv);encodeTuple [a.1,store v.vk a.2]) := by
  sorry
