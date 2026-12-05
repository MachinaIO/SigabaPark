import Definitions.Def_Foundations_CipherFixedQuery
import Definitions.Def_Foundations_PRG

open Foundations SigabaNeo Cslib.Probability.PMF

theorem Foundations.NextBit.prefix_machine (p : PRG.Params) (im : Impl PRG.sig) (i : Fin p.outLen) (D : Machine) :
    let A := QFetchU.machine (unary i.val) i.val D
    let game := (uniformWord p.seedLen).bind fun s => (PRG.gen p im s).bind fun r =>
      (D.run (r.take i.val)).map fun w => (r,(w,some i.val))
    PRG.predExp p im A = game ∧ A.cost ≤ QFetchU.factor 0 i.val i.val * D.cost ∧
      (PRG.Unpredictable p im →
        IndistBits p.secBits (QFetchU.factor 0 i.val i.val * D.cost)
          (prob game (fun z => PRG.predWins z.1 z.2)) (1/2)) := by
  sorry
