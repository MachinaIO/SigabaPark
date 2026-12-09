import Definitions.Def_Foundations_Yao_AuthRedTransportCost

/-! Polynomial clock and description bounds for the terminal reduction. -/
namespace Foundations.Yao.AuthRedTerminalCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling GlueP GGMHM ElGamalM PrepWriter MerkleBounds
open AuthRedBounds

theorem queueCost {n : Args → ℕ} (hn : P n) :
    P (fun a => (AuthRedQueue.machine (PRF.paramsWord (prfParams a.k a.κ a.ι)) (zStar a.p a.ι) a.κ a.p.outputs (n a)).cost) := by
  have bκ := hκ
  have bpw := hpw
  have bz := hz
  have boutputs := houtputs

  let pw := fun a : Args => PRF.paramsWord (prfParams a.k a.κ a.ι)
  let z := fun a : Args => zStar a.p a.ι
  change P (fun a => (pw a).length) at bpw
  change P (fun a => (z a).length) at bz
  have key : P (fun a => pcount ((AuthRedRow.keyW a.κ).code 0)) := by
    apply Poly.of_le _ (fun a : Args => (AuthRedRow.keyW a.κ).count 0)
    simp only [AuthRedRow.keyW,PrepRow.key,PrepRow.invert,PrepRow.atBit,test,slice];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  have job : P (fun a => pcount ((AuthRedRow.jobW (pw a) (z a) a.κ).code 0)) := by
    apply Poly.of_le _ (fun a : Args => (AuthRedRow.jobW (pw a) (z a) a.κ).count 0)
    simp only [AuthRedRow.jobW,tuple,framed,cat,test,slice,lit,List.length_nil,List.length_replicate];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  have row : P (fun a => pcount (AuthRedRow.row (pw a) (z a) a.κ)) := by
    simp only [AuthRedRow.row,AuthRedRow.lenP,AuthRedRow.compareP,AuthRedRow.flagsP,AuthRedRow.appendFlag,
      nop,pcount,pcount_dropL];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  have fin : P (fun a => pcount ((AuthRedScan.finish (n a)).code 0)) := by
    apply Poly.of_le _ (fun a : Args => (AuthRedScan.finish (n a)).count 0)
    simp only [AuthRedScan.finish,tuple,framed,cat,slice,lit,List.length_nil];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  have check : P (fun a => pcount (AuthRedToken.reader (n a))) := by
    apply Poly.of_le _ (fun a : Args => (AuthRedToken.cert (n a)).2.2.le);repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  apply Poly.of_le _ (fun a : Args => cost_parseM_le [1,2]
    (AuthRedQueue.cert (pw a) (z a) a.κ a.p.outputs (n a)).1 (n a+1) (n a))
  simp only [AuthRedQueue.core,AuthRedQueue.setup,AuthRedNormalize.code,AuthRedToken.validate,AuthRedToken.check,
    AuthRedScan.scan,AuthRedScan.step,pcount,pcount_iter,pcount_rdL,pcount_rdN,pcount_putW,
    List.length_cons,List.length_nil,List.length_replicate,nop];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)

theorem terminal {n : Args → ℕ} (hn : P n) :
    P (fun a => (AuthRedTerminal.machine a.p a.k a.κ a.ι a.j (n a) a.M).cost) := by
  have bk := hk
  have bκ := hκ
  have bι := hι
  have boutputs := houtputs
  have bM := hM
  have bmt := hmt
  have bpw := hpw

  let r := fun a : Args => AuthRedRecover.machine a.p a.κ a.j (n a)
  let b := fun a : Args => AuthRedRoute.machine a.p a.κ (r a).time
  have hr : P (fun a => (r a).cost) := AuthRedTransportCost.recover hn
  have hb : P (fun a => (b a).cost) := AuthRedTransportCost.route (time hr)
  have hc := queueCost ((time hb).add boutputs)
  have ba : P (fun a => (AuthRedBatch.machine a.p.outputs a.k a.κ a.ι a.M).cost) := by
    apply Poly.of_le _ (fun a : Args => AuthRedBatch.cost_machine a.p.outputs a.k a.κ a.ι a.M)
    unfold AuthRedBatch.work MaskLoop.rotateClock unfrT MLoop.appTime AuthRedBatch.budget MaskLoop.callBound;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  exact comp hr (comp hb (comp hc ba))

theorem last : P (fun a => (AuthRedLast.machine a.p a.k a.κ a.ι a.j a.T a.M).cost) := by
  have bT := hT
  have bE := hE
  have bmt := hmt

  let n := fun a : Args => AuthRedLast.budget a.p a.κ a.T a.M.time
  have hn : P n := by unfold n AuthRedLast.budget;repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  let a := fun v : Args => AuthRedLast.start (n v)
  have ha : P (fun v => (a v).cost) := by
    have hw : P (fun v => pcount ((AuthRedLast.openW (n v)).code 0)) := by
      apply Poly.of_le _ (fun v : Args => (AuthRedLast.openW (n v)).count 0)
      simp only [AuthRedLast.openW,tuple,framed,cat,slice,lit,List.length_nil];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
    apply Poly.of_le _ (fun v : Args => cost_parseM_le [1,2] (AuthRedLast.cert (n v)).1 (n v+1) (4*n v+2))
    simp only [AuthRedLast.pre,pcount,pcount_rdN,List.length_cons,List.length_nil];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  let b := fun v : Args => AuthRedTerminal.machine v.p v.k v.κ v.ι v.j (n v) v.M
  have hb : P (fun v => (b v).cost) := terminal hn
  let d := fun v : Args => (a v).time+(b v).time
  have hd : P d := (time ha).add (time hb)
  have fin : P (fun v => (AuthRedLast.finish (d v)).cost) := by
    have hw : P (fun v => pcount ((AuthRedLast.closeW (d v)).code 0)) := by
      apply Poly.of_le _ (fun v : Args => (AuthRedLast.closeW (d v)).count 0)
      simp only [AuthRedLast.closeW,tuple,framed,cat,test,slice,lit,List.length_cons,List.length_nil];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
    apply Poly.of_le _ (fun v : Args => cost_parseM_le [1,2] ((AuthRedLast.closeW (d v)).lf 0) (d v+1) (4*d v+2))
    simp only [List.length_cons,List.length_nil];repeat' (first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply maximum)
  exact comp ha (comp (carry hb (time ha)) fin)

end Foundations.Yao.AuthRedTerminalCost
