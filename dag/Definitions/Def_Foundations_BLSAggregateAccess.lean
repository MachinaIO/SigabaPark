import Definitions.Def_Foundations_BLSAggregatePublic
/-! # Native fetch and fuel installation for the aggregate forger -/
namespace Foundations.BLSAggregateAccess
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ROM Pairing BLSAggregateROM BLSAggregateClient
open ShamirRoot Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter GlueP
open BLSAggregateSetup (view state)
abbrev W := List Bool

def readInputW (B : ℕ) := field B 1
noncomputable def readInput (B : ℕ) := route B [1,2,3,4,5,6] (readInputW B)
theorem readInput_run (B : ℕ) (x pk u v tok tab : W) (h : (encodeTuple [x,pk,u,v,tok,tab]).length≤B) :
    (readInput B).M.run (encodeTuple [x,pk,u,v,tok,tab]) = PMF.pure (x) := by
  rw [readInput,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have len (zz : W) (hx : zz∈[x,pk,u,v,tok,tab]) := (field_len _ zz hx).trans h
  have hx := len x (by simp)
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [readInputW,view,state,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    Function.update_apply,List.take_of_length_le hx,List.take_of_length_le hpk,List.take_of_length_le hu,List.take_of_length_le hv,List.take_of_length_le htok,List.take_of_length_le htab]

theorem readInput_bound {ι : Type} {z : ι → ℕ} : BLSRouteCost.Controlled z (fun _ b => readInput b) := by
  intro b hb
  simp only [readInput,readInputW,route,tuple,framed,lit,cat,field,slice,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow

noncomputable def fetch (B : ℕ) := chain (BLSQuotaPorts.openState B) fun C =>
  chain (BLSAccess.fetchArgs C) (fun D => first D (readInput D))
theorem fetch_run (B : ℕ) (q gas x pk u v tok tab : W)
    (h : (encodeTuple [q,encodeTuple [gas,state x pk u v tok tab]]).length≤B) :
    (fetch B).M.run (encodeTuple [q,encodeTuple [gas,state x pk u v tok tab]]) =
      PMF.pure (encodeTuple [x,encodeTuple [gas,state x pk u v tok tab]]) := by
  let st := state x pk u v tok tab
  apply pure_chain _ _ _ _ ((BLSQuotaPorts.openState_run _ _ _ h).trans (congrArg PMF.pure (BLSQuotaMachine.append_tuple [q] [gas,st])))
  intro h₁
  apply pure_chain _ _ _ _ (BLSAccess.fetchArgs_run _ q gas st h₁)
  intro h₂
  rw [first_run _ _ _ _ h₂]
  unfold st state
  rw [readInput_run _ x pk u v tok tab ((field_len _ _ List.mem_cons_self).trans h₂),PMF.pure_map]

theorem setup_law (g : ℕ) (M : Machine) (w : W) :
    (BLSAccess.setup g M).run w=(M.run w).map (BLSFuelMachine.envelope g) := by
  rw [BLSAccess.setup,Machine.run_andThenLin,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro s hs
  have hl := MLoop.length_le_time_of_mem_run M w s hs
  rw [run_boundedM _ ((BLSAccess.wrapWriter g M.time).lf _) ((BLSAccess.wrapWriter g M.time).cf _),List.take_of_length_le (hl.trans (Nat.le_succ _))]
  rw [(BLSAccess.wrapWriter g M.time).run_code _ _ (by simp [inputStore,Function.update_apply])]
  simp (config:={decide:=true}) [BLSAccess.wrapWriter,value_tuple,lit,slice,env,port,inputStore,put,Function.update_apply,Yao.QueryBytes.enc_zero,
    List.take_of_length_le hl,BLSFuelMachine.envelope,Function.comp_apply]
end Foundations.BLSAggregateAccess
