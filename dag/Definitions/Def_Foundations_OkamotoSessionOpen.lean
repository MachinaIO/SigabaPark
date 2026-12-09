import Definitions.Def_Foundations_OkamotoSessionDynamic
import Definitions.Def_Foundations_OkamotoSessionNonce

namespace Foundations.OkamotoSessionOpen
open SigabaNeo Cslib DLog SigmaActiveFiveGame
abbrev Word := List Bool
noncomputable def machine (P : ZpParams) (t cap : ℕ) (i : SigmaOrRawIndex.Args) :=
  OkamotoSessionDynamic.machine i (OkamotoSessionNonce.machine P t cap).M
theorem opening (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (h : ZMod P.q) (t cap : ℕ)
    (i : SigmaOrRawIndex.Args) (phase : Bool) (bank : Bank) (pre : Word) (space : bank.length ≤ i.T)
    (ctx : (encodeTuple [P.elt h.val,pre]).length≤cap)
    (fit : (encodeTuple [phase::pack bank,encodeTuple [P.elt h.val,pre]]).length ≤ i.N) :
    (machine P t cap i).run (encodeTuple [phase::pack bank,encodeTuple [P.elt h.val,pre]])=
      (Okamoto.drawPair P.q t).map fun r =>
        let m := Okamoto.model P v h
        SigmaOrRawOpen.reply i.T phase bank (m.vword (m.linear 0 r)) (pre++Turing.MultiTapeTM.frame (m.xword r)) := by
  let m := Okamoto.model P v h
  let row := fun r => (m.vword (m.linear 0 r),pre++Turing.MultiTapeTM.frame (m.xword r))
  let D := (Okamoto.drawPair P.q t).map row
  have eq := OkamotoSessionNonce.run P v h t cap pre ctx
  have law : (OkamotoSessionNonce.machine P t cap).M.run (encodeTuple [P.elt h.val,pre])=D.map (fun z => encodeTuple [z.1,z.2]) := by
    simp only [eq,D,PMF.map_comp];rfl
  exact (OkamotoSessionDynamic.run i _ phase bank _ fit space D law).trans (PMF.map_comp _ _ _)
end Foundations.OkamotoSessionOpen
