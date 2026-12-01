import Definitions.Def_Foundations_BonehBoyenJournalCollision

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.JournalCollision
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Pairing PuncturedPoints
open RSAHashWires RSAHashStages ShamirRoot
open CertifiedOutput (twistPt gt)

theorem solution (P : CP) (l d H s : ℕ) (op : Bool) (hq : 3<P.val.q) (hl : l≤CurveField.W P.val.q)
    (ds : List ℕ) (hard : qSDH.HardAt ⟨P.val,d,ds⟩ H) (A : Machine) (budget : 2^s*factor P l d op≤2^H) :
    WinBits s A.cost (A.solveProb (game P l d op)) :=
  Foundations.BonehBoyen.JournalCollision.bits P l d H s op hq hl ds hard A budget
