import Definitions.Def_Foundations_Cascade_PacketCostRules

/-! # Uniform public cost of the complete cascade packet machine -/
namespace Foundations.Cascade.ResumeCost
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot PacketRoute MerkleBounds Yao.PrepWriter
open PublicPacketCost PacketCostRules NMAC GGMHM

theorem idStageP : S (fun _ => ResumeMachine.idStage) := by
  intro g hg
  simp only [ResumeMachine.idStage,pcount]
  repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact tc | with_reducible exact saved | with_reducible exact ac | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem openFixedP : S (fun x => ResumeMachine.openFixed x.k) := by
  intro g hg
  have hsub : P (fun x => x.k-1) := kl.of_le (fun _ => Nat.sub_le ..)
  simp only [ResumeMachine.openFixed,ResumeMachine.openFixedW,ResumeMachine.fixed,ResumeMachine.blankAfter,unary,List.length_replicate,route,tuple,cat,framed,lit,blank,test,field,slice,List.length_cons,List.length_nil]
  repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact tc | with_reducible exact saved | with_reducible exact ac | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem childP : S (fun x => ResumeMachine.child x.k (T x)) := by
  intro g hg
  simp only [ResumeMachine.child,ChildPacket.output,route,tuple,cat,framed,lit,blank,test,field,slice,List.length_cons,List.length_nil]
  repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact tc | with_reducible exact saved | with_reducible exact ac | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem selectP : S (fun x => ResumeMachine.select x.k (T x)) := by
  intro g hg
  simp only [ResumeMachine.select]
  repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact tc | with_reducible exact saved | with_reducible exact ac | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem putNodeP : S (fun x => ResumeMachine.putNode (T x)) := by
  intro g hg
  simp only [ResumeMachine.putNode]
  repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact tc | with_reducible exact saved | with_reducible exact ac | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem shortP : S (fun x => ResumeMachine.short x.k) := by
  intro g hg
  simp only [ResumeMachine.short,pcount_frmL,List.length_cons,List.length_nil]
  repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact tc | with_reducible exact saved | with_reducible exact ac | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem splitP : S (fun x _ => ResumeMachine.split x.n x.ell) := by
  intro g hg
  simp only [ResumeMachine.split,SplitQuery.cap]
  repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact tc | with_reducible exact saved | with_reducible exact ac | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem gateP : S (fun x _ => ResumeMachine.gate (params x) (T x)) := by
  intro g hg
  simp only [ResumeMachine.gate,params,cp,prfP,cascadeParams,HistoryScan.cap]
  repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact tc | with_reducible exact saved | with_reducible exact ac | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem lookP : S (fun x => ResumeMachine.look (T x)) := by
  intro g hg
  simp only [ResumeMachine.look]
  repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact tc | with_reducible exact saved | with_reducible exact ac | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem coreP : S (fun x _ => ResumeMachine.core x.s x.k x.n x.ell x.f) := by
  intro g hg
  obtain ⟨K,e,h⟩ := Tape.cost_machine_uniform
  have sc : P Args.s := coord fun x => by unfold sum;omega
  have fc : P (fun x => (x.f.machine PRF.Alg.eval).cost) :=
    linear fun x => (lower x).2.1.trans_eq (scale x).symm
  have wp : P (fun x => (Tape.baseW x.s x.k x.n).length) := by
    simp only [Tape.baseW,Tape.baseP,prfP,PRF.paramsWord,PRFMAC.length_four,unary,List.length_replicate]
    repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact tc | with_reducible exact saved | with_reducible exact ac | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have cb : P (fun x => Tape.bound (Tape.baseW x.s x.k x.n) [] x.k x.n x.ell) := by
    simp only [Tape.bound,List.length_nil]; repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact tc | with_reducible exact saved | with_reducible exact ac | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  let z := fun x : Args => (Tape.baseW x.s x.k x.n).length + Tape.bound (Tape.baseW x.s x.k x.n) [] x.k x.n x.ell
    +x.ell+(x.f.machine PRF.Alg.eval).cost+1
  have hz : P z := by unfold z; repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact tc | with_reducible exact saved | with_reducible exact ac | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  apply Poly.of_le (g := fun x => (GlueP.wordMP (Turing.MultiTapeTM.frame [])).cost+K*(z x)^e)
  · repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact tc | with_reducible exact saved | with_reducible exact ac | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  · intro x
    change (Forward.core x.s x.k x.n x.ell x.f).cost≤_
    unfold Forward.core
    split
    · omega
    · exact (h _ _ _ _ (z x) (by unfold z;omega) (by unfold z;omega) (by unfold z;omega)
        (by unfold z;omega) (by unfold z;omega)).trans (Nat.le_add_left ..)

theorem randomP : S (fun x => ResumeMachine.readRandom x.k (T x)) :=
  series (fun g hg => firstP (childP g hg) hg) (series childJoinP childJobP)

theorem readP : S (fun x => ResumeMachine.readCell x.k (T x)) :=
  series cellSplitP (series cellBranchP (branch idStageP randomP))

theorem evalP : S (fun x => ResumeMachine.evalCell x.s x.k x.n x.ell (T x) x.f) :=
  series readP (carried keyJobP coreP doneCellP)

theorem updateP : S (fun x => ResumeMachine.updateNode (T x)) :=
  series longWriteP (series nodePartsP (carried nodePutP putNodeP nodeOutP))

theorem longP : S (fun x => ResumeMachine.long x.s x.k x.n x.ell (T x) x.f) :=
  carried longPrepP selectP (carried longEvalP evalP updateP)

theorem dispatchP : S (fun x => ResumeMachine.dispatch x.s x.k x.n x.ell (T x) x.f) :=
  series expandSplitP (series depthArgsP (branch shortP longP))

theorem freshP : S (fun x => ResumeMachine.fresh x.s x.k x.n x.ell (T x) x.f) :=
  carried splitArgsP splitP (carried dispatchArgsP dispatchP (series writeHistoryP saveP))

theorem lookupP : S (fun x => ResumeMachine.lookupAndRun x.s x.k x.n x.ell (T x) x.f) :=
  carried lookupArgsP lookP (series expandLookupP (series guardP (branch idStageP freshP)))

theorem postP : S PacketMachine.post :=
  series openPhaseP (series openFixedP (series openHistoryP (carried gateArgsP gateP lookupP)))

theorem modeP : S (fun _ => PacketMachine.mode) := by
  intro g hg
  have hw : P (fun x => (PacketMachine.argsW (g x+1)).bound) := by
    simp only [PacketMachine.argsW,tuple,framed,cat,lit,field,slice,List.length_nil]
    repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact tc | with_reducible exact saved | with_reducible exact ac | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have hc : P (fun x => pcount ((PacketMachine.argsW (g x+1)).code 0)) := by
    apply Poly.of_le ((MerkleBounds.const 2).mul hw)
    intro x;simpa using (PacketMachine.argsW (g x+1)).count 0
  simp only [PacketMachine.mode,PacketMachine.prog,PacketMachine.selector,pcount,SigabaNeo.Tape.Prog.nop,GlueP.pcount_rdL,
    List.length_cons,List.length_nil]
  repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact tc | with_reducible exact saved | with_reducible exact ac | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem complete : P (fun x => (PacketMachine.stage x).bound) := by
  have hp : S (fun x _ => PacketMachine.pre x) := fun _ _ => preparer
  apply series modeP (branch hp postP) PacketMachine.capacity
  change P (fun x => 4*(T x+x.k+E x+3))
  repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact tc | with_reducible exact saved | with_reducible exact ac | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

noncomputable def args (x : Args) := ForwardReduction.args x.s x.k x.n x.ell x.s' x.A (PacketMachine.stage x).M (E x)

theorem reduced : ∃ K D : ℕ,∀ x,(ForwardCost.reduction (args x)).cost≤K*(total x)^D := by
  have hsize : P (fun x => ForwardCost.size (args x)) := by
    have hm := complete.of_le (fun x => (PacketMachine.stage x).cost)
    have hss : P Args.s' := coord fun x => by unfold sum;omega
    unfold ForwardCost.size args ForwardReduction.args
    simp only [PrefixFreePRF.paramsWord,cp,cascadeParams,prfP,encodeTuple_cons,encodeTuple_nil,
      List.length_append,length_frame,unary,List.length_replicate,List.length_nil]
    repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact tc | with_reducible exact saved | with_reducible exact ac | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  obtain ⟨K,D,h⟩ := ForwardCost.uniform
  have hh : P (fun x => (ForwardCost.reduction (args x)).cost) :=
    ((MerkleBounds.const K).mul ((hsize.add (MerkleBounds.const 1)).pow D)).of_le (fun x => h (args x))
  obtain ⟨a,b,hab⟩ := hh
  exact ⟨a,b,fun x => by simpa only [scale] using hab x⟩

end Foundations.Cascade.ResumeCost
