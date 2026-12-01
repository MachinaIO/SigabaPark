import Definitions.Def_Foundations_BonehBoyenSecondSearch

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.SecondSearch
open SigabaNeo Cslib Pairing PuncturedPoints RSAHashStages RSAHashWires ShamirRoot
open CertifiedOutput (gt twistPt)
open scoped ENNReal

theorem Foundations.BonehBoyen.second_orientation_search_bits (P : CP) (hq : 3<P.val.q) (d H s : ℕ) (ds : List ℕ) (us : List (F P))
    (hard : qSDH.HardAt ⟨P.val,d,ds⟩ H) (budget : 2^s*factor P d≤2^H) (A : Machine) :
    WinBits s A.cost (A.solveProb (game P d us)) := by sorry
