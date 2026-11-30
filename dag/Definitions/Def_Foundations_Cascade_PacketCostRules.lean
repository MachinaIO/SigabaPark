import Definitions.Def_Foundations_Cascade_PacketMachine

/-! # Uniform bounds for parameterized packet stages

A stage family sends any polynomial input bound to a polynomial machine
bound. This property composes without expanding the clocks of earlier stages.
-/
namespace Foundations.Cascade.PacketCostRules
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot PacketRoute MerkleBounds Yao.PrepWriter
open PublicPacketCost

def S (a : Args → ℕ → Stage) := ∀ g : Args → ℕ,P g → P (fun x => (a x (g x)).bound)

theorem firstP {a : Args → Stage} {g : Args → ℕ} (ha : P (fun x => (a x).bound)) (hg : P g) :
    P (fun x => (first (g x) (a x)).bound) := by
  unfold first Carry.onFirstFactor
  dsimp only
  repeat' first
    | with_reducible assumption | with_reducible exact kl | with_reducible exact nl
    | with_reducible exact el | with_reducible exact tc | with_reducible exact ic
    | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow
    | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem series {a b : Args → ℕ → Stage} (ha : S a) (hb : S b) :
    S (fun x N => PacketChain.chain (a x N) (b x)) :=
  fun g hg => seqP (ha _ hg) (hb _ (ha _ hg))

theorem carried {a m b : Args → ℕ → Stage} (ha : S a) (hm : S m) (hb : S b) :
    S (fun x N => PacketChain.carry (a x N) (m x) (b x)) :=
  series ha (series (fun g h => firstP (hm g h) h) hb)

theorem branch {a b : Args → ℕ → Stage} (ha : S a) (hb : S b) :
    S (fun x N => PacketBranch.stage N (a x N) (b x N)) := by
  intro g hg
  let B := fun x => 4*(g x+(a x (g x)).bound+(b x (g x)).bound+2)
  have aa := ha g hg
  have bb := hb g hg
  have hB : P B := by unfold B; repeat' first
    | with_reducible assumption | with_reducible exact kl | with_reducible exact nl
    | with_reducible exact el | with_reducible exact tc | with_reducible exact ic
    | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow
    | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have sw : P (fun x => (route (B x) [1,2,3] (PacketBranch.swap (B x))).bound) := by
    simp only [route,PacketBranch.swap,tuple,cat,framed,lit,field,slice,List.length_cons,List.length_nil]; repeat' first
    | with_reducible assumption | with_reducible exact kl | with_reducible exact nl
    | with_reducible exact el | with_reducible exact tc | with_reducible exact ic
    | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow
    | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have pk : P (fun x => (route (B x) [1,2,3] (PacketBranch.pick (B x))).bound) := by
    simp only [route,PacketBranch.pick,blank,field,slice,List.length_cons,List.length_nil]; repeat' first
    | with_reducible assumption | with_reducible exact kl | with_reducible exact nl
    | with_reducible exact el | with_reducible exact tc | with_reducible exact ic
    | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow
    | with_reducible apply Poly.add | with_reducible apply Poly.mul
  exact seqP (firstP aa hB) (seqP sw (seqP (firstP bb hB) pk))

theorem route_linear (ins : List (Fin 42)) (w : ℕ → Writer) (c : ℕ)
    (h : ∀ N,(w N).bound ≤ c*(N+1)) : S (fun _ N => route N ins (w N)) := by
  intro g hg
  have hw := ((MerkleBounds.const c).mul (hg.add (MerkleBounds.const 1))).of_le (fun x => h (g x))
  change P (fun x => GGMHM.KM*(g x + ins.length*(8*(g x+1)+2) + 2*(w (g x)).bound+2)^2)
  have parse := (MerkleBounds.const ins.length).mul
    (((MerkleBounds.const 8).mul (hg.add (MerkleBounds.const 1))).add (MerkleBounds.const 2))
  have count := (MerkleBounds.const 2).mul hw
  exact (MerkleBounds.const GGMHM.KM).mul ((((hg.add parse).add count).add (MerkleBounds.const 2)).pow 2)

theorem cellSplitP : S (fun _ => ResumeRoutes.cellSplit) := by
  apply route_linear _ _ ((ResumeRoutes.cellSplitW 1).bound)
  intro N
  simp [ResumeRoutes.cellSplitW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem cellBranchP : S (fun _ => ResumeRoutes.cellBranch) := by
  apply route_linear _ _ ((ResumeRoutes.cellBranchW 1).bound)
  intro N
  simp [ResumeRoutes.cellBranchW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem childJoinP : S (fun _ => ResumeRoutes.childJoin) := by
  apply route_linear _ _ ((ResumeRoutes.childJoinW 1).bound)
  intro N
  simp [ResumeRoutes.childJoinW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem childJobP : S (fun _ => ResumeRoutes.childJob) := by
  apply route_linear _ _ ((ResumeRoutes.childJobW 1).bound)
  intro N
  simp [ResumeRoutes.childJobW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem keyJobP : S (fun _ => ResumeRoutes.keyJob) := by
  apply route_linear _ _ ((ResumeRoutes.keyJobW 1).bound)
  intro N
  simp [ResumeRoutes.keyJobW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem doneCellP : S (fun _ => ResumeRoutes.doneCell) := by
  apply route_linear _ _ ((ResumeRoutes.doneCellW 1).bound)
  intro N
  simp [ResumeRoutes.doneCellW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem longPrepP : S (fun _ => ResumeRoutes.longPrep) := by
  apply route_linear _ _ ((ResumeRoutes.longPrepW 1).bound)
  intro N
  simp [ResumeRoutes.longPrepW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem longEvalP : S (fun _ => ResumeRoutes.longEval) := by
  apply route_linear _ _ ((ResumeRoutes.longEvalW 1).bound)
  intro N
  simp [ResumeRoutes.longEvalW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem longWriteP : S (fun _ => ResumeRoutes.longWrite) := by
  apply route_linear _ _ ((ResumeRoutes.longWriteW 1).bound)
  intro N
  simp [ResumeRoutes.longWriteW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem nodePartsP : S (fun _ => ResumeRoutes.nodeParts) := by
  apply route_linear _ _ ((ResumeRoutes.nodePartsW 1).bound)
  intro N
  simp [ResumeRoutes.nodePartsW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem nodePutP : S (fun _ => ResumeRoutes.nodePut) := by
  apply route_linear _ _ ((ResumeRoutes.nodePutW 1).bound)
  intro N
  simp [ResumeRoutes.nodePutW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem nodeOutP : S (fun _ => ResumeRoutes.nodeOut) := by
  apply route_linear _ _ ((ResumeRoutes.nodeOutW 1).bound)
  intro N
  simp [ResumeRoutes.nodeOutW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem expandSplitP : S (fun _ => ResumeRoutes.expandSplit) := by
  apply route_linear _ _ ((ResumeRoutes.expandSplitW 1).bound)
  intro N
  simp [ResumeRoutes.expandSplitW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem depthArgsP : S (fun _ => ResumeRoutes.depthArgs) := by
  apply route_linear _ _ ((ResumeRoutes.depthArgsW 1).bound)
  intro N
  simp [ResumeRoutes.depthArgsW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem openPhaseP : S (fun _ => ResumeRoutes.openPhase) := by
  apply route_linear _ _ ((ResumeRoutes.openPhaseW 1).bound)
  intro N
  simp [ResumeRoutes.openPhaseW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem openHistoryP : S (fun _ => ResumeRoutes.openHistory) := by
  apply route_linear _ _ ((ResumeRoutes.openHistoryW 1).bound)
  intro N
  simp [ResumeRoutes.openHistoryW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem gateArgsP : S (fun _ => ResumeRoutes.gateArgs) := by
  apply route_linear _ _ ((ResumeRoutes.gateArgsW 1).bound)
  intro N
  simp [ResumeRoutes.gateArgsW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem lookupArgsP : S (fun _ => ResumeRoutes.lookupArgs) := by
  apply route_linear _ _ ((ResumeRoutes.lookupArgsW 1).bound)
  intro N
  simp [ResumeRoutes.lookupArgsW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem expandLookupP : S (fun _ => ResumeRoutes.expandLookup) := by
  apply route_linear _ _ ((ResumeRoutes.expandLookupW 1).bound)
  intro N
  simp [ResumeRoutes.expandLookupW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem guardP : S (fun _ => ResumeRoutes.guard) := by
  apply route_linear _ _ ((ResumeRoutes.guardW 1).bound)
  intro N
  simp [ResumeRoutes.guardW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem splitArgsP : S (fun _ => ResumeRoutes.splitArgs) := by
  apply route_linear _ _ ((ResumeRoutes.splitArgsW 1).bound)
  intro N
  simp [ResumeRoutes.splitArgsW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem dispatchArgsP : S (fun _ => ResumeRoutes.dispatchArgs) := by
  apply route_linear _ _ ((ResumeRoutes.dispatchArgsW 1).bound)
  intro N
  simp [ResumeRoutes.dispatchArgsW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem writeHistoryP : S (fun _ => ResumeRoutes.writeHistory) := by
  apply route_linear _ _ ((ResumeRoutes.writeHistoryW 1).bound)
  intro N
  simp [ResumeRoutes.writeHistoryW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

theorem saveP : S (fun _ => ResumeRoutes.save) := by
  apply route_linear _ _ ((ResumeRoutes.saveW 1).bound)
  intro N
  simp [ResumeRoutes.saveW,tuple,cat,framed,lit,blank,test,field,slice]
  omega

end Foundations.Cascade.PacketCostRules
