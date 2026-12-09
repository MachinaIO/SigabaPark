import Definitions.Def_Foundations_FSStatementSimulator
import Definitions.Def_Foundations_FSSimPacket

/-! A single programmable-ROM proof simulator for all statement lengths below
one public cap. The simulator's raw two-field reply is validated on tape. -/
namespace Foundations.FSMixedWidthProof
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM SigmaProtocol FSConversationInstall FSProgrammedOutputTape
open Yao.PrepWriter Cascade.PacketRoute GlueP GGMHM ShamirRoot

def padExpr (N : ℕ) := tuple [field N 1,field N 2,lit [],lit []]
noncomputable def pad (H : ℕ) := route (4*H+2) [1,2] (padExpr (4*H+2))

theorem pad_law (H : ℕ) (x c : ROM.Word) (hx : x.length≤H) (hc : c.length≤H) :
    (pad H).M.run (encodeTuple [x,c])=PMF.pure (encodeTuple [x,c,[],[]]) := by
  have fit : (encodeTuple [x,c]).length≤4*H+2 := by simp [GGM.length_encodeTuple'];omega
  rw [pad,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl fit]
  simp [padExpr,value_tuple,field,lit,slice,env,port,ld,updApp,List.take_of_length_le (by omega : x.length≤4*H+2),
    List.take_of_length_le (by omega : c.length≤4*H+2)]

noncomputable def normalize (H : ℕ) := (pad H).M.andThenLin (SigmaVariablePacket.machine H)
noncomputable def sample (M : Machine) (n h : ℕ) :=
  (FSSimPacket.sampler M n h).andThenLin (normalize (M.time+h))

theorem transcript {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (n : ℕ) (y : R.Y) (hp : (SigmaProtocol.paramsWord R p).length≤n) (hy : (R.encY y).length≤n) (hh : p.chalLen≤n) :
    (sample (I.machine Alg.simulate) n p.chalLen).run (encodeTuple [SigmaProtocol.paramsWord R p,R.encY y])=
      (uniformWord p.chalLen).bind fun c => (SigmaProtocol.simulate p I y c).map (fun v => encodeTuple [v.1,c,v.2]) := by
  rw [sample,Machine.run_andThenLin,FSSimPacket.rawLaw _ _ _ _ _ hp hy hh,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  rw [PMF.bind_map]
  simp only [SigmaProtocol.simulate,out2,SigabaNeo.Impl.run,PMF.map_comp]
  rw [←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro raw hr
  have a := MLoop.length_le_time_of_mem_run _ _ _ hr
  have b := BitString.length_of_mem_support_uniformList hc
  simp only [Function.comp_apply]
  rw [normalize,Machine.run_andThenLin,pad_law _ raw c (by omega) (by omega),PMF.pure_bind]
  exact SigmaVariablePacket.law _ raw c [] [] (by omega) (by omega) (by simp) (by simp)

def input (pw y : ROM.Word) (s : ROM.State) := encodeTuple (encodeTuple [pw,y]::tail y s)
open FSStatementSimulator (host limit)
open FiatShamirROMProgramming
theorem law {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (n N : ℕ) (y : R.Y)
    (hp : (SigmaProtocol.paramsWord R p).length≤n) (hy : (R.encY y).length≤n) (hh : p.chalLen≤n) (s : ROM.State) (hi : (input (SigmaProtocol.paramsWord R p) (R.encY y) s).length≤N) :
    (host (sample (I.machine Alg.simulate) n p.chalLen) N).run (input (SigmaProtocol.paramsWord R p) (R.encY y) s) =
      (simulated p I y s (R.encY y)).map packed := by
  let M := sample (I.machine Alg.simulate) n p.chalLen
  let S := FSConversationInstall.machine (limit N M.time)
  let target (tr : ROM.Word) := S.M.run (encodeTuple (tr::tail (R.encY y) s))
  let w := encodeTuple [SigmaProtocol.paramsWord R p,R.encY y]
  have hr : (host M N).run (input (SigmaProtocol.paramsWord R p) (R.encY y) s)=(M.run w).bind target := by
    rw [host,Machine.run_andThenLin,input,encodeTuple_cons,Carry.run_onFirst M N w (encodeTuple (tail (R.encY y) s)) hi,PMF.bind_map]
    apply congrArg (PMF.bind (M.run w))
    funext tr
    simp only [target,encodeTuple_cons,Function.comp_apply,S]
  rw [hr,show M.run w=_ from transcript p I n y hp hy hh,PMF.bind_bind,simulated,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  rw [PMF.bind_map,PMF.map_comp,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro tz ht
  apply FSConversationInstall.run
  have mem : encodeTuple [tz.1,c,tz.2] ∈ (M.run w).support := by
    rw [show M.run w=_ from transcript p I n y hp hy hh]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨c,hc,(PMF.mem_support_map_iff ..).mpr ⟨tz,ht,rfl⟩⟩
  have htr := MLoop.length_le_time_of_mem_run M w _ mem
  simp only [input,encodeTuple_cons,Turing.MultiTapeTM.length_frame,List.length_append] at hi htr ⊢
  dsimp only [limit];omega


open ElGamalM
def headBound (n h : ℕ) := KM*(10000*(n+h+1))^2
def normBound (H : ℕ) := 500000*(KM*(100*(4*H+3))^2)*(KM*(200*(H+1))^2)
def sampleBound (m n h : ℕ) := 500000*(500000*headBound n h*(Carry.onFirstFactor (FSSimPacket.room n)*m))*normBound (m+h)
def hostBound (m n h N : ℕ) :=
  let S := sampleBound m n h
  500000*(Carry.onFirstFactor N*S)*(500000^2*(KM*(10000*(FSStatementSimulator.limit N S+1))^2)^3)

private theorem normalize_cost (H : ℕ) : (normalize H).cost≤normBound H := by
  have a : (pad H).M.cost≤KM*(100*(4*H+3))^2 := by
    apply (pad H).cost.trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [pad,route,padExpr,tuple,lit,field,slice,framed,cat];omega
  have b : (SigmaVariablePacket.machine H).cost≤KM*(200*(H+1))^2 := by
    apply (cost_parseM_le _ (SigmaVariablePacket.shape H).1 _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [SigmaVariablePacket.core,SigmaVariablePacket.good,SigmaVariablePacket.bad,frmL,nop,pcount,pcount_rdN,pcount_frmN];omega
  exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b)

theorem price (M : Machine) (n h N : ℕ) :
    (host (sample M n h) N).cost≤hostBound M.cost n h N := by
  have a : (FSSimPacket.headM n h).cost≤headBound n h := by
    apply (cost_parseCM_le _ _ (FSSimPacket.shape ..).1 _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [headBound,FSSimPacket.code,pcount,pcount_frmL,FSSimPacket.room];omega
  have b := Carry.cost_onFirst_le M (FSSimPacket.room n)
  have c : (FSSimPacket.sampler M n h).cost ≤ 500000*headBound n h*(Carry.onFirstFactor (FSSimPacket.room n)*M.cost) :=
    (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ a) b)
  have t : M.time≤M.cost := Nat.le_add_right ..
  have d : (normalize (M.time+h)).cost≤normBound (M.cost+h) :=
    (normalize_cost _).trans (by unfold normBound;gcongr)
  have e : (sample M n h).cost≤sampleBound M.cost n h :=
    (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ c) d)
  have f : (sample M n h).time≤sampleBound M.cost n h := (Nat.le_add_right ..).trans e
  apply (FSStatementSimulator.host_cost ..).trans
  dsimp only [hostBound,FSStatementSimulator.limit]
  gcongr
end Foundations.FSMixedWidthProof
