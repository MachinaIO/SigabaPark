import Definitions.Def_Foundations_BonehBoyenStrongDHAnswer

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.StrongDHAnswer
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSAHashWires RSAHashStages ShamirRoot PuncturedPoints

theorem solution (P : CP) (hq : 3<P.val.q) (a c w blind : F P) (us : List (F P))
    (nonzero : blind≠0) (fresh : c∉us) (verified : w*(a+c)=blind*ExceptionalSchedule.value us a) :
    (stage P).M.cost≤(stage P).bound ∧
    ((stage P).M.run (forgedTape P a c w blind us)).support ⊆ SearchWrapper.sdhOK P.val a.val := by
  apply Foundations.BonehBoyen.StrongDHAnswer.accepted <;> assumption
