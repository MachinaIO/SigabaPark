import Definitions.Def_Foundations_ClockBatch

open Foundations SigabaNeo

theorem solution (w : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (c : ℕ) (Q : Machine)
    (t : ℕ) (k : List Bool) (hk : k.length=p.keyLen) (d : ShamirQuotient.K w=p.inLen)
    (clock : t<2^w) (period : 30<2^w) (nowrap : ClockOTP.slot t+c<2^p.inLen) :
    (ClockBatch.machine w p I c Q).cost ≤ ClockBatch.bound w p I c Q ∧
    let xs := ClockBatch.points p.inLen (ClockOTP.slot t) c
    (ClockBatch.machine w p I c Q).run (SigabaNeo.Lattices.Algo.toBits w t ++ k) =
      (RevocationTree.Batch.allCalls (PRFOutputBlocks.Generator.evaluator I)
        (xs.map (RevocationTree.SenderPrep.arg (PRF.paramsWord p) k))).bind (fun vs => Q.run (encodeTuple vs)) := by
  exact ⟨ClockBatch.cost ..,ClockBatch.law w p I c Q t k hk d clock period nowrap⟩
