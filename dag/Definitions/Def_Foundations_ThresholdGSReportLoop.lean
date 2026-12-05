import Definitions.Def_Foundations_ThresholdGSProgrammablePorts

/-! # Reusing one programmable GS prover across a sequence of decryption shares
The cursor carries the remaining verification-key and share frames, the
public ciphertext base, the completed reports and the live oracle state. -/
namespace Foundations.ThresholdGSReportLoop
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter

def unpackW (B : ℕ) := let f:=field B; cat (f 1) (tuple [f 2,f 3,f 4,f 5,f 6,f 7])
noncomputable def unpack (B : ℕ) := route B [1,2,3,4,5,6,7,8] (unpackW B)
theorem unpack_run (B : ℕ) (packed share keys shares acc base view old : ROM.Word) (h : (encodeTuple [packed,share,keys,shares,acc,base,view,old]).length≤B) :
    (unpack B).M.run (encodeTuple [packed,share,keys,shares,acc,base,view,old])=PMF.pure (packed ++ encodeTuple [share,keys,shares,acc,base,view]) := by
  rw [unpack,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[packed,share,keys,shares,acc,base,view,old]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [unpackW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l packed (by simp)),List.take_of_length_le (l share (by simp)),List.take_of_length_le (l keys (by simp)),List.take_of_length_le (l shares (by simp)),List.take_of_length_le (l acc (by simp)),List.take_of_length_le (l base (by simp)),List.take_of_length_le (l view (by simp)),List.take_of_length_le (l old (by simp))]

def updateW (B : ℕ) := let f:=field B; tuple [f 2,f 7,f 4,f 5,cat (f 6) (framed (cat (f 3) (framed (f 1)))),f 8]
noncomputable def update (B : ℕ) := route B [1,2,3,4,5,6,7,8] (updateW B)
theorem update_run (B : ℕ) (proof st share keys shares acc base view : ROM.Word) (h : (encodeTuple [proof,st,share,keys,shares,acc,base,view]).length≤B) :
    (update B).M.run (encodeTuple [proof,st,share,keys,shares,acc,base,view])=PMF.pure (encodeTuple [st,base,keys,shares,acc ++ MultiTapeTM.frame (share++MultiTapeTM.frame proof),view]) := by
  rw [update,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[proof,st,share,keys,shares,acc,base,view]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [updateW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l proof (by simp)),List.take_of_length_le (l st (by simp)),List.take_of_length_le (l share (by simp)),List.take_of_length_le (l keys (by simp)),List.take_of_length_le (l shares (by simp)),List.take_of_length_le (l acc (by simp)),List.take_of_length_le (l base (by simp)),List.take_of_length_le (l view (by simp))]

def finishW (B : ℕ) := let f:=field B; tuple [f 5,tuple [f 7,f 8]]
noncomputable def finish (B : ℕ) := route B [1,2,3,4,5,6,7,8] (finishW B)
theorem finish_run (B : ℕ) (args share keys shares acc base view st : ROM.Word) (h : (encodeTuple [args,share,keys,shares,acc,base,view,st]).length≤B) :
    (finish B).M.run (encodeTuple [args,share,keys,shares,acc,base,view,st])=PMF.pure (encodeTuple [acc,encodeTuple [view,st]]) := by
  rw [finish,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[args,share,keys,shares,acc,base,view,st]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [finishW,value_tuple,cat,framed,field,slice,env,port,ld,updApp,Function.update_apply,
    List.take_of_length_le (l args (by simp)),List.take_of_length_le (l share (by simp)),List.take_of_length_le (l keys (by simp)),List.take_of_length_le (l shares (by simp)),List.take_of_length_le (l acc (by simp)),List.take_of_length_le (l base (by simp)),List.take_of_length_le (l view (by simp)),List.take_of_length_le (l st (by simp))]

def work (w B : ℕ) := let f:=field B; let l:=2*w+1
  let key := slice 3 0 l
  let share := slice 4 0 l
  let stmt := cat key (cat (framed (f 2)) share)
  tuple [tuple [lit [],f 1,stmt],share,slice 3 l B,slice 4 l B,f 5,f 2,f 6,f 1]

noncomputable def prepare (w B : ℕ) := route B [1,2,3,4,5,6] (work w B)
def input (s b keys shares acc v : ROM.Word) := encodeTuple [s,b,keys,shares,acc,v]
def cursor (w : ℕ) (s b keys shares acc v : ROM.Word) :=
  let l:=2*w+1
  let head:=shares.take l
  encodeTuple [encodeTuple [[],s,keys.take l++MultiTapeTM.frame b++head],head,keys.drop l,shares.drop l,acc,b,v,s]

theorem prepare_run (w B : ℕ) (s b k z a v : ROM.Word) (fit : (input s b k z a v).length≤B) :
    (prepare w B).M.run (input s b k z a v)=PMF.pure (cursor w s b k z a v) := by
  unfold input at fit ⊢
  rw [prepare,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl fit]
  have len (x) (hx : x∈[s,b,k,z,a,v]) := (field_len _ _ hx).trans fit
  have hk : (k.drop (2*w+1)).length≤B := by have := len k (by simp);simp;omega
  have hz : (z.drop (2*w+1)).length≤B := by have := len z (by simp);simp;omega
  simp (config:={decide:=true}) [work,cursor,value_tuple,cat,framed,lit,field,slice,env,port,ld,updApp,
    List.take_of_length_le hk,List.take_of_length_le hz,List.append_assoc,
    List.take_of_length_le (len s (by simp)),List.take_of_length_le (len b (by simp)),
    List.take_of_length_le (len a (by simp)),List.take_of_length_le (len v (by simp))]

noncomputable def advance (w B : ℕ) :=
  chain (unpack B) (fun b => chain (update b) (fun c => prepare w c))

theorem advance_run (w B : ℕ) (p s share ks zs acc base view old : ROM.Word)
    (h : (encodeTuple [encodeTuple [p,s],share,ks,zs,acc,base,view,old]).length ≤ B) :
    (advance w B).M.run (encodeTuple [encodeTuple [p,s],share,ks,zs,acc,base,view,old]) =
      PMF.pure (cursor w s base ks zs (acc++MultiTapeTM.frame (share++MultiTapeTM.frame p)) view) := by
  apply pure_chain _ _ _ _ (unpack_run _ _ _ _ _ _ _ _ _ h)
  intro room
  have eq : encodeTuple [p,s] ++ encodeTuple [share,ks,zs,acc,base,view] =
      encodeTuple [p,s,share,ks,zs,acc,base,view] := by simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [eq] at room ⊢
  apply pure_chain _ _ _ _ (update_run _ _ _ _ _ _ _ _ _ room)
  exact fun cap => prepare_run _ _ _ _ _ _ _ _ cap

noncomputable def loop (M : Machine) (w B K : ℕ) :=
  MLoop.loopMachine M (advance w B).M (finish B).M B K

theorem cost (M : Machine) (w B K : ℕ) :
    (loop M w B K).cost ≤ MLoop.loopC (advance w B).M (finish B).M B K * M.cost^6 :=
  MLoop.cost_loopMachine_le_pow ..

end Foundations.ThresholdGSReportLoop
