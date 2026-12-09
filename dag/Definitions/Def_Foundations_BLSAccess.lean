import Definitions.Def_Foundations_BLSFuelMachine
import Definitions.Def_Foundations_BLSTerminalMachine
import Definitions.Def_Foundations_BLSClosedDriver

/-! # Entry, fetch and exit for the BLS native state -/
namespace Foundations.BLSAccess
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ROM GGMHM GlueP Yao.PrepWriter
open Cascade.PacketRoute Cascade.PacketChain ShamirRoot BLSQuotaPorts BLSQuotaMachine
abbrev W := List Bool

def fetchArgsW (B : ℕ) := tuple [field B 3,tuple [field B 2,field B 3]]
noncomputable def fetchArgs (B : ℕ) := route B [1,2,3] (fetchArgsW B)

theorem fetchArgs_run (B : ℕ) (q gas st : W) (h : (encodeTuple [q,gas,st]).length≤B) :
    (fetchArgs B).M.run (encodeTuple [q,gas,st]) = PMF.pure (encodeTuple [st,encodeTuple [gas,st]]) := by
  rw [fetchArgs,route_run _ _ _ _ (by unfold GlueP.Reserved; decide) (by decide) (by decide) rfl h]
  have len (w : W) (hw : w∈[q,gas,st]) := (field_len _ _ hw).trans h
  have hq := len q (by simp)
  have hgas := len gas (by simp)
  have hst := len st (by simp)
  simp (config:={decide:=true}) [fetchArgsW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,hq,hgas,hst]

def publicKeyW (B : ℕ) := field B 1
noncomputable def publicKey (B : ℕ) := route B [1,2,3,4,5] (publicKeyW B)

theorem publicKey_run (B : ℕ) (pk u v tok tab : W) (h : (encodeTuple [pk,u,v,tok,tab]).length≤B) :
    (publicKey B).M.run (encodeTuple [pk,u,v,tok,tab]) = PMF.pure (pk) := by
  rw [publicKey,route_run _ _ _ _ (by unfold GlueP.Reserved; decide) (by decide) (by decide) rfl h]
  have len (w : W) (hw : w∈[pk,u,v,tok,tab]) := (field_len _ _ hw).trans h
  have hpk := len pk (by simp)
  have hu := len u (by simp)
  have hv := len v (by simp)
  have htok := len tok (by simp)
  have htab := len tab (by simp)
  simp (config:={decide:=true}) [publicKeyW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,hpk,hu,hv,htok,htab]

def dropFuelW (B : ℕ) := tuple [field B 1,field B 3]
noncomputable def dropFuel (B : ℕ) := route B [1,2,3] (dropFuelW B)

theorem dropFuel_run (B : ℕ) (w gas st : W) (h : (encodeTuple [w,gas,st]).length≤B) :
    (dropFuel B).M.run (encodeTuple [w,gas,st]) = PMF.pure (encodeTuple [w,st]) := by
  rw [dropFuel,route_run _ _ _ _ (by unfold GlueP.Reserved; decide) (by decide) (by decide) rfl h]
  have len (x : W) (hx : x∈[w,gas,st]) := (field_len _ _ hx).trans h
  have hw := len w (by simp)
  have hgas := len gas (by simp)
  have hst := len st (by simp)
  simp (config:={decide:=true}) [dropFuelW,cat,lit,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,hw,hgas,hst]

noncomputable def fetch (B : ℕ) := chain (openState B) fun C =>
  chain (fetchArgs C) (fun D => first D (publicKey D))

theorem fetch_run (B : ℕ) (q gas pk u v tok tab : W)
    (h : (encodeTuple [q,encodeTuple [gas,state pk u v tok tab]]).length≤ B) :
    (fetch B).M.run (encodeTuple [q,encodeTuple [gas,state pk u v tok tab]]) =
      PMF.pure (encodeTuple [pk,encodeTuple [gas,state pk u v tok tab]]) := by
  let st := state pk u v tok tab
  apply pure_chain _ _ _ _ ((openState_run _ _ _ h).trans (congrArg PMF.pure (append_tuple [q] [gas,st])))
  intro h₁
  apply pure_chain _ _ _ _ (fetchArgs_run _ q gas st h₁)
  intro h₂
  rw [first_run _ _ _ _ h₂]
  unfold st state
  rw [publicKey_run _ pk u v tok tab ((field_len _ _ List.mem_cons_self).trans h₂),PMF.pure_map]

noncomputable def finish (B : ℕ) (M : Machine) :=
  chain (openState B) fun C => seq (dropFuel C) (BLSVerifyMachine.evaluator M)

theorem finish_run (B : ℕ) (M : Machine) (w gas st : W) (h : (encodeTuple [w,encodeTuple [gas,st]]).length≤ B) :
    (finish B M).M.run (encodeTuple [w,encodeTuple [gas,st]]) = M.run (encodeTuple [w,st]) := by
  apply pure_chain _ _ _ _ ((openState_run _ _ _ h).trans (congrArg PMF.pure (append_tuple [w] [gas,st])))
  intro hl
  exact followed _ _ _ _ (dropFuel_run _ w gas st hl)

def wrapWriter (g B : ℕ) := tuple [lit (List.replicate g true),slice 0 0 B]
noncomputable def setup (g : ℕ) (M : Machine) :=
  M.andThenLin (boundedM ((wrapWriter g M.time).code 0) M.time)

theorem setup_run (g : ℕ) (M : Machine) (x st : W) (h : M.run x=PMF.pure st) :
    (setup g M).run x=PMF.pure (BLSFuelMachine.envelope g st) := by
  have hl := MLoop.length_le_time_of_mem_run M x st (by simp [h])
  rw [setup,Machine.run_andThenLin,h,PMF.pure_bind,run_boundedM _ ((wrapWriter g M.time).lf _)
    ((wrapWriter g M.time).cf _),List.take_of_length_le (hl.trans (Nat.le_succ _))]
  rw [(wrapWriter g M.time).run_code _ _ (by simp [inputStore,Function.update_apply])]
  simp (config:={decide:=true}) [wrapWriter,value_tuple,lit,slice,env,port,inputStore,put,
    Function.update_apply,Yao.QueryBytes.enc_zero,List.take_of_length_le hl,BLSFuelMachine.envelope]

end Foundations.BLSAccess
