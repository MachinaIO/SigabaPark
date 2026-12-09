import Definitions.Def_Foundations_ThresholdVESSEndpointCost

/-! Bounds for verifier and prover packet routes, shared-cache handling,
and total proof normalization, including malformed inputs. -/
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
namespace Foundations.ThresholdVESSEndpointCost
open SigabaNeo SigabaNeo.Lattices.Algo Cslib MerkleBounds ShamirRoot Cascade.PacketRoute
open Yao.PrepWriter

theorem VESSDealerRoutesLaunchP : Family (fun i D => ThresholdVESSDealerRoutes.launch D (PrimeShamirTapeSchemes.pack i.b i.x)) := by
  intro g hg
  simp only [ThresholdVESSDealerRoutes.launch,ThresholdVESSDealerRoutes.launchW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSDealerRoutesDrawP : Family (fun i D => ThresholdVESSDealerRoutes.draw D ) := by
  intro g hg
  simp only [ThresholdVESSDealerRoutes.draw,ThresholdVESSDealerRoutes.drawW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSDealerRoutesSplitRawP : Family (fun i D => ThresholdVESSDealerRoutes.splitRaw D ) := by
  intro g hg
  simp only [ThresholdVESSDealerRoutes.splitRaw,ThresholdVESSDealerRoutes.splitRawW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSDealerRoutesQueryP : Family (fun i D => ThresholdVESSDealerRoutes.query D ) := by
  intro g hg
  simp only [ThresholdVESSDealerRoutes.query,ThresholdVESSDealerRoutes.queryW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSDealerRoutesSplitHashP : Family (fun i D => ThresholdVESSDealerRoutes.splitHash D ) := by
  intro g hg
  simp only [ThresholdVESSDealerRoutes.splitHash,ThresholdVESSDealerRoutes.splitHashW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSDealerRoutesRespondP : Family (fun i D => ThresholdVESSDealerRoutes.respond D (List.replicate (i.b-i.hash.outLen) false)) := by
  intro g hg
  have padP : P (fun i => i.b-i.hash.outLen) := bP.of_le (fun _ => Nat.sub_le ..)
  simp only [ThresholdVESSDealerRoutes.respond,ThresholdVESSDealerRoutes.respondW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSDealerRoutesFinishP : Family (fun i D => ThresholdVESSDealerRoutes.finish D ) := by
  intro g hg
  simp only [ThresholdVESSDealerRoutes.finish,ThresholdVESSDealerRoutes.finishW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSMalformedRoutesDupP : Family (fun i D => ThresholdVESSMalformedRoutes.dup D ) := by
  intro g hg
  simp only [ThresholdVESSMalformedRoutes.dup,ThresholdVESSMalformedRoutes.dupW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSMalformedRoutesUnpairP : Family (fun i D => ThresholdVESSMalformedRoutes.unpair D ) := by
  intro g hg
  simp only [ThresholdVESSMalformedRoutes.unpair,ThresholdVESSMalformedRoutes.unpairW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSMalformedRoutesExchangeP : Family (fun i D => ThresholdVESSMalformedRoutes.exchange D ) := by
  intro g hg
  simp only [ThresholdVESSMalformedRoutes.exchange,ThresholdVESSMalformedRoutes.exchangeW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSMalformedRoutesUnfourP : Family (fun i D => ThresholdVESSMalformedRoutes.unfour D ) := by
  intro g hg
  simp only [ThresholdVESSMalformedRoutes.unfour,ThresholdVESSMalformedRoutes.unfourW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSMalformedRoutesAssembleP : Family (fun i D => ThresholdVESSMalformedRoutes.assemble D i.salt (ThresholdVESSRejectLaw.A i.N i.d i.w) (ThresholdVESSRejectLaw.S i.N i.d i.b) (ThresholdVESSBoardCheck.baseSize i.N i.d i.w) (ThresholdVESSBoardCheck.baseSize i.N i.d i.w) (toBits i.b 0) (PrimeShamirTapeSchemes.pack i.b i.x)) := by
  intro g hg
  simp only [ThresholdVESSMalformedRoutes.assemble,ThresholdVESSMalformedRoutes.assembleW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSMalformedRoutesBranchP : Family (fun i D => ThresholdVESSMalformedRoutes.branch D ) := by
  intro g hg
  simp only [ThresholdVESSMalformedRoutes.branch,ThresholdVESSMalformedRoutes.branchW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSMalformedRoutesRejectP : Family (fun i D => ThresholdVESSMalformedRoutes.reject D ) := by
  intro g hg
  simp only [ThresholdVESSMalformedRoutes.reject,ThresholdVESSMalformedRoutes.rejectW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSHashRoutesRequestP : Family (fun i D => ThresholdVESSHashRoutes.request D (toBits i.b 0) (PrimeShamirTapeSchemes.pack i.b i.x)) := by
  intro g hg
  simp only [ThresholdVESSHashRoutes.request,ThresholdVESSHashRoutes.requestW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSHashRoutesSpreadP : Family (fun i D => ThresholdVESSHashRoutes.spread D ) := by
  intro g hg
  simp only [ThresholdVESSHashRoutes.spread,ThresholdVESSHashRoutes.spreadW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSHashRoutesDecisionP : Family (fun i D => ThresholdVESSHashRoutes.decision D (List.replicate (i.b-i.hash.outLen) false)) := by
  intro g hg
  have padP : P (fun i => i.b-i.hash.outLen) := bP.of_le (fun _ => Nat.sub_le ..)
  simp only [ThresholdVESSHashRoutes.decision,ThresholdVESSHashRoutes.decisionW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem GSShareProofRoutesRequestP : Family (fun i D => ThresholdGSShareProofRoutes.request D ) := by
  intro g hg
  simp only [ThresholdGSShareProofRoutes.request,ThresholdGSShareProofRoutes.requestW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem GSPublicHashMachinePrepP : Family (fun i D => ThresholdGSPublicHashMachine.prep D ) := by
  intro g hg
  simp only [ThresholdGSPublicHashMachine.prep,ThresholdGSPublicHashMachine.prepW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem GSPublicHashMachineSpreadP : Family (fun i D => ThresholdGSPublicHashMachine.spread D ) := by
  intro g hg
  simp only [ThresholdGSPublicHashMachine.spread,ThresholdGSPublicHashMachine.spreadW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem GSPublicHashMachinePackP : Family (fun i D => ThresholdGSPublicHashMachine.pack D ) := by
  intro g hg
  simp only [ThresholdGSPublicHashMachine.pack,ThresholdGSPublicHashMachine.packW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSPrivateHashPrepP : Family (fun i D => ThresholdVESSPrivateHash.prep D ) := by
  intro g hg
  simp only [ThresholdVESSPrivateHash.prep,ThresholdVESSPrivateHash.prepW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem GSBoundedHashGuardStageP : Family (fun i D => ThresholdGSBoundedHash.guardStage D i.hash.maxInput) := by
  intro g hg
  simp only [ThresholdGSBoundedHash.guardStage,ThresholdGSBoundedHash.guardW,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem GSBoundedHashSelectMP : Family (fun i D => ThresholdGSBoundedHash.selectM D ) := by
  intro g hg
  simp only [ThresholdGSBoundedHash.selectM,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSBoundedProverSwapP : Family (fun i D => ThresholdVESSBoundedProver.swap D ) := by
  intro g hg
  simp only [ThresholdVESSBoundedProver.swap,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSTotalProverRejectP : Family (fun i D => ThresholdVESSTotalProver.reject D ) := by
  intro g hg
  simp only [ThresholdVESSTotalProver.reject,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem VESSTotalVerifierForceBadP : Family (fun i D => ThresholdVESSTotalVerifier.forceBad D ) := by
  intro g hg
  simp only [ThresholdVESSTotalVerifier.forceBad,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem CascadePacketBranchSwapP : Family (fun i D => route D [1,2,3] (Cascade.PacketBranch.swap D)) := by
  intro g hg
  simp only [Cascade.PacketBranch.swap,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem CascadePacketBranchPickP : Family (fun i D => route D [1,2,3] (Cascade.PacketBranch.pick D)) := by
  intro g hg
  simp only [Cascade.PacketBranch.pick,route,tuple,framed,cat,lit,test,blank,field,slice,List.length_cons,List.length_nil,List.length_replicate,length_toBits,PrimeShamirTapeSchemes.pack_length,ThresholdVESSRejectLaw.A,ThresholdVESSRejectLaw.S,ThresholdVESSBoardCheck.baseSize]
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem hashFinish : Family (fun _ => ThresholdGSPublicHashMachine.finish) :=
  chainF GSPublicHashMachineSpreadP GSPublicHashMachinePackP
theorem pubHash : Family (fun i D => ThresholdGSPublicHashMachine.stage D i.rows i.workspace i.hash.outLen) :=
  chainF GSShareProofRoutesRequestP (carryF GSPublicHashMachinePrepP (fixedF _ cacheP) hashFinish)
theorem privHash : Family (fun i D => ThresholdVESSPrivateHash.stage D i.rows i.workspace i.hash.outLen) :=
  chainF GSShareProofRoutesRequestP (carryF VESSPrivateHashPrepP (fixedF _ cacheP) hashFinish)
theorem boundedHash : Family (fun i D => ThresholdGSBoundedHash.stage i.hash D i.rows i.workspace) :=
  chainF GSShareProofRoutesRequestP (carryF GSBoundedHashGuardStageP pubHash GSBoundedHashSelectMP)
theorem normEnv : Family (fun _ D => SigmaParallel.stage (ThresholdVESSNormalizeEnvelope.machine D)) := by
  intro g hg
  apply Poly.of_le (z:=size) _ (fun (i : Inputs) => ThresholdVESSNormalizeEnvelope.cost (g i))
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem normTrans : Family (fun _ D => SigmaParallel.stage (ThresholdVESSNormalizeTranscript.machine D)) := by
  intro g hg
  apply Poly.of_le (z:=size) _ (fun (i : Inputs) => ThresholdVESSNormalizeTranscript.cost (g i))
  with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
theorem parseF : Family (fun _ => ThresholdVESSTotalParse.stage) := chainF VESSMalformedRoutesDupP
  (chainF (firstF normEnv) (chainF VESSMalformedRoutesUnpairP (chainF VESSMalformedRoutesExchangeP
    (chainF (firstF normTrans) VESSMalformedRoutesUnfourP))))
theorem branchF {a b : Inputs → ℕ → Stage} (ha : Family a) (hb : Family b) :
    Family (fun i D => Cascade.PacketBranch.stage D (a i D) (b i D)) := by
  intro g hg
  let z := fun i => 4*(g i+(a i (g i)).bound+(b i (g i)).bound+2)
  have h1 := ha g hg
  have h2 := hb g hg
  have hz : P z := by unfold z;with_reducible repeat' first | assumption | exact coinP | exact slotP | exact coordP | apply fixedP | exact NP | exact kP | exact dP | exact wP | exact bP | exact tP | exact saltP | exact capP | exact rowsP | exact workspaceP | exact maxInputP | exact outLenP | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  exact GQCost.sqStage (GQExtractCost.carry hz h1) (GQCost.sqStage (CascadePacketBranchSwapP z hz)
    (GQCost.sqStage (GQExtractCost.carry hz h2) (CascadePacketBranchPickP z hz)))
end Foundations.ThresholdVESSEndpointCost
