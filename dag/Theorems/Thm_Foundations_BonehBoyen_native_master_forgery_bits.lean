import Definitions.Def_Foundations_BonehBoyenMasterForgery

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.MasterForgery
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Pairing PuncturedPoints
open Cascade.PacketRoute Yao.PrepWriter

theorem Foundations.BonehBoyen.native_master_forgery_bits (P : CP) (l d H s : ℕ) (hl : l≤CurveField.W P.val.q) (ds : List ℕ) (E : Evaluator P.val)
    (hard : dCDH.HardAt ⟨P.val,d,ds⟩ H) (A : Machine) (budget : 2^s*factor P A.time l d E≤2^H) :
    WinBits s A.cost (A.solveProb (game P A.time l d)) := by sorry
