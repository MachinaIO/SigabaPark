import Definitions.Def_Foundations_BonehBoyenMasterSearch

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.MasterSearch
open SigabaNeo Cslib Pairing PuncturedPoints RSAHashStages RSAHashWires ShamirRoot
open scoped ENNReal

theorem solution (P : CP) (d H s : ℕ) (ds : List ℕ) (E : Evaluator P.val)
    (hard : dCDH.HardAt ⟨P.val,d,ds⟩ H)
    (budget : 2^s*multiplier P d (MasterMachine.stage P d E).bound≤2^H) (A : Machine) :
    WinBits s A.cost (A.solveProb (game P d)) :=
  Foundations.BonehBoyen.MasterSearch.bits P d H s ds E hard budget A
