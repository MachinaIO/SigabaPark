import Definitions.Def_Foundations_LamportR_Handler

open SigabaNeo Foundations

theorem solution (p : Lamport.Params) :
    Nonempty (Foundations.LamportR.HandlerKit p) :=
  ⟨LamportH.kit p⟩
