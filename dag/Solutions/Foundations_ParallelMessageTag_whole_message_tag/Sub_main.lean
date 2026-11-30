import Definitions.Def_Foundations_ParallelMessageTag

set_option maxHeartbeats 1200000
open Foundations
open SigabaNeo Cslib Turing EncodedPRF PrefixCBCExpansion PRFOutputBlocks HashComposeMachineView
open HashIndexedXor (positions)
open Foundations.ParallelMessageTag

theorem solution {p L : ℕ} [NeZero p] (b : PRF.Params) (index : Fin L ↪ ZMod p) (k : ZMod p)
    (q : ParallelMACGame.Msg p L) (E : Machine) (f : Block b.inLen → Block b.outLen) (x : W) :
    let xs := (positions q).toList
    let e := fun i : Fin xs.length => address b.inLen index k (xs.get i)
    let M := machine b xs.length e E
    let h := ParallelMACGame.hash (f ∘ address b.inLen index k) q
    xs.length≤L ∧ M.cost≤ParallelTagSchedule.factor 0 b xs.length e *
      (500000*(ParallelTagFold.machine (params 0 b xs.length) b.outLen xs.length).cost*E.cost) ∧
    M.runWith (PRF.evalOracle b.inLen (PRF.applyFun f)) x ()=(E.run (PRF.funWord h)).map (·,()) := by
  exact Foundations.ParallelMessageTag.whole b index k q E f x
