import Definitions.Def_Foundations_BonehBoyenCollisionScan

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.CollisionScan
open SigabaNeo Cslib Pairing PuncturedPoints Yao.PrepWriter ShamirRoot Cascade.PacketRoute Cascade.PacketChain
open scoped ENNReal

theorem solution (P : CP) (l d Q : ℕ) [NeZero Q] (op : Bool) (hq : 3<P.val.q) (hl : l≤CurveField.W P.val.q)
    (ds : List ℕ) (A : Machine) : ∃ j : Fin Q,
    prob (joint P d A) (fun z => ∃ i : Fin Q,indexed P l op A.time i z.1 z.2) ≤
      Q*(qSDH.problem ⟨P.val,d,ds⟩).gain (solver P l d op j A) ∧
      (solver P l d op j A).cost≤factor P l d op A.time j*A.cost :=
  Foundations.BonehBoyen.CollisionScan.any P l d Q op hq hl ds A
