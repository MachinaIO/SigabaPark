import Definitions.Def_Foundations_FSGuestTransition
import Definitions.Def_Foundations_GeneralLamportRedLength

/-! # Native signing instruction for the fixed-coin ROM signature guest
The instruction checks the message length against the public finite set and
returns the signature while prepending its programmed table entry and signed
message. The tape receives the current signing sample and the serialized
table and log. Rejection preserves both serialized lists. -/
namespace Foundations.FSGuestSigningTape
open SigabaNeo Cslib ROM SigabaNeo.Tape.Prog Turing.MultiTapeTM GlueP ElGamalM
open FSSignatureReplay FSClockedReplay FSReplayPass Yao.PrepWriter Cascade.PacketRoute ShamirRoot
open GeneralLamport.Native.QueryLength
open Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction
def mask (ps : Signature.Params) := (List.range ((encFinset ps.msgLens).length+1)).map (fun k => decide (k∈ps.msgLens))
theorem msg (ps : Signature.Params) (m : ROM.Word) : short (mask ps) m.length=decide (Signature.IsMsg ps m) := by
  by_cases h : m.length<(encFinset ps.msgLens).length+1
  · rw [short,List.getD_eq_getElem _ _ (by simpa [mask] using h : m.length<(mask ps).length)]
    simp [mask,Signature.IsMsg,HasLen];rfl
  · have no : ¬ Signature.IsMsg ps m := fun ok => h (Nat.lt_succ_of_le (le_length_encFinset ok))
    rw [short,List.getD_eq_default _ _ (by simp [mask];omega),decide_eq_false no]
def room (n : ℕ) := 24*(n+1)
def prepare (ps : Signature.Params) (n : ℕ) := tuple [writer 1 (mask ps),field n 1,field n 2,field n 3,field n 4,field n 5,field n 6]
def stored (n : ℕ) := tuple [tuple [field n 2,field n 3],lit [false],tuple [field n 4,lit []]]
def transact (n : ℕ) := test 1 0
  (tuple [tuple [field n 3,field n 5],cat (framed (stored n)) (field n 6),cat (framed (field n 2)) (field n 7)])
  (tuple [lit [],field n 6,field n 7])
noncomputable def stage (ps : Signature.Params) (n : ℕ) := seq
  (route (room n) [1,2,3,4,5,6] (prepare ps n)) (route (room n) [1,2,3,4,5,6,7] (transact n))
def row {p : SigmaProtocol.Params} (e : ROM.Word × Challenge p × Option ℕ) :=
  (e.1,e.2.2.isSome,encodeTuple [List.ofFn e.2.1,List.replicate (e.2.2.getD 0) true])
def entry {p : SigmaProtocol.Params} (e : ROM.Word × Challenge p × Option ℕ) := GGM.encE (row (p:=p) e)
def table {p : SigmaProtocol.Params} (s : Cache p) := encodeTuple (s.table.map (entry (p:=p)))
theorem law (ps : Signature.Params) (p : SigmaProtocol.Params) (m : ROM.Word) (s : Cache p) (n : ℕ)
    (sample : Sample p) (fit : ∀ w ∈ [m,sample.1,List.ofFn sample.2.1,sample.2.2,table s,encodeTuple s.log],w.length≤n) :
    let r := (signer ps p).step sample m
    (stage ps n).M.run (encodeTuple [m,sample.1,List.ofFn sample.2.1,sample.2.2,table s,encodeTuple s.log])=
      PMF.pure (encodeTuple [r.1,table (s.record r.2),encodeTuple (s.record r.2).log]) := by
  intro r
  rcases sample with ⟨t,c,z⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,Prod.fst,Prod.snd] at fit
  obtain ⟨hm,ht,hc,hz,hs,hl⟩ := fit
  specialize hl _ rfl
  have hs2 : (encodeTuple (s.table.map (entry (p:=p)))).length≤n := hs
  let b := decide (Signature.IsMsg ps m)
  have head : (route (room n) [1,2,3,4,5,6] (prepare ps n)).M.run
      (encodeTuple [m,t,List.ofFn c,z,table s,encodeTuple s.log])=
      PMF.pure (encodeTuple [[b],m,t,List.ofFn c,z,table s,encodeTuple s.log]) := by
    rw [route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl
      (by simp [room,encodeTuple_cons,encodeTuple_nil] at hc ⊢;omega)]
    simp (config:={decide:=true}) [prepare,value_tuple,writer,msg,b,field,slice,env,port,ld,updApp,Function.update_apply,
      List.take_of_length_le hm,List.take_of_length_le ht,List.take_of_length_le hc,List.take_of_length_le hz,
      List.take_of_length_le hs,List.take_of_length_le hs2,List.take_of_length_le hl]
  rw [stage,followed _ _ _ _ head,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl
    (by simp [room,encodeTuple_cons,encodeTuple_nil] at hc ⊢;omega)]
  by_cases ok : Signature.IsMsg ps m <;>
    simp (config:={decide:=true}) [r,signer,ok,b,transact,test,stored,value_tuple,lit,cat,framed,field,slice,env,port,ld,updApp,
      Function.update_apply,State.record,table,entry,row,GGM.encE,FiatShamirROMProgramming.coordinate,encodeTuple_cons,encodeTuple_nil,
      List.take_of_length_le hm,List.take_of_length_le ht,List.take_of_length_le hc,List.take_of_length_le hz,
      List.take_of_length_le hs,List.take_of_length_le hs2,List.take_of_length_le hl]
theorem uniform : ∃ C d : ℕ,∀ (ps : Signature.Params) (n : ℕ),
    (stage ps n).M.cost≤C*((encFinset ps.msgLens).length+n+1)^d := by
  let K := 500000*GGMHM.KM^2*100000^4
  refine ⟨K,4,?_⟩
  intro ps n
  let l := (encFinset ps.msgLens).length
  have a : (route (room n) [1,2,3,4,5,6] (prepare ps n)).bound≤GGMHM.KM*(100000*(l+n+1))^2 := by
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [route,room,prepare,tuple,cat,framed,lit,field,slice,writer,mask,l];omega
  have b : (route (room n) [1,2,3,4,5,6,7] (transact n)).bound≤GGMHM.KM*(100000*(l+n+1))^2 := by
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [route,room,transact,test,stored,tuple,cat,framed,lit,field,slice];omega
  apply (stage ps n).cost.trans
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 a) b).trans_eq (by dsimp [K,l];ring)
end Foundations.FSGuestSigningTape
