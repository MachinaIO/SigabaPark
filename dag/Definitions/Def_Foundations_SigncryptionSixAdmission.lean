import Definitions.Def_Foundations_SigncryptionSixChannels
/-! # Protected and cross-sender decisions of the signed six-port adapter
The protected port fixes both the sender verification key and identity. The
cross port uses the supplied verification key but forbids impersonation of
the protected sender. A rejection never consumes a host decryption call. -/
namespace Foundations.SigncryptionSixAdmission
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange
open SigncryptionSixChannels (Keys pre front cross)
abbrev W := List Bool
private theorem scanLast (B : ℕ) (z : W) (h : z.length<cap B) :
    scan (cap B) (MultiTapeTM.frame z)=(z,[]) := by simpa using scan_frame z [] (cap B) h
theorem protectedWire (B : ℕ) (vk sid c sig : W) (fit : ∀ z∈[vk,sid,c,sig],z.length≤B) :
    (router (front B vk sid).block).run (encodeTuple [encodeTuple [c,sig],[]])=
      PMF.pure (encodeTuple [encodeTuple [vk,sid,c,sig],[]]) := by
  have hv:=fit vk (by simp);have hs:=fit sid (by simp);have hc:=fit c (by simp);have hz:=fit sig (by simp)
  let q:=encodeTuple [c,sig]
  have hq : q.length<cap B := by simp [q,PRFMAC.length_two,cap];omega
  have raw : encodeTuple [q,[]]=MultiTapeTM.frame q++MultiTapeTM.frame [] := by simp [encodeTuple_cons,encodeTuple_nil]
  have req : q=MultiTapeTM.frame c++MultiTapeTM.frame sig := by simp [q,encodeTuple_cons,encodeTuple_nil]
  have a:=scan_frame q (MultiTapeTM.frame []) (cap B) hq
  have b:=scan_frame c (MultiTapeTM.frame sig) (cap B) (by unfold cap;omega)
  have d:=scanLast B sig (by unfold cap;omega)
  change (router _).run (encodeTuple [q,[]])=_
  rw [raw,run_move] <;> simp [front,Move.seq,Move.softRead,Move.literal,Move.write,inputStore,a,
    show scan (cap B) (MultiTapeTM.frame q++[false])=(q,[false]) from a] <;>
    simp [req,b,d,encodeTuple_cons,encodeTuple_nil,List.append_assoc] <;> unfold cap at * <;> omega

theorem crossWire (B : ℕ) (protectedId sid c : W) (hp : protectedId.length≤B) (hs : sid.length≤B) (hc : c.length≤B) :
    (router (cross B protectedId).block).run (encodeTuple [encodeTuple [c,sid]])=
      PMF.pure (if sid=protectedId then [] else encodeTuple [encodeTuple [c,sid]]) := by
  let q:=encodeTuple [c,sid]
  have hq : q.length<cap B := by simp [q,PRFMAC.length_two,cap];omega
  have a:=scanLast B q hq
  have b:=scan_frame c (MultiTapeTM.frame sid) (cap B) (by unfold cap;omega)
  have d:=scanLast B sid (by unfold cap;omega)
  have req : q=MultiTapeTM.frame c++MultiTapeTM.frame sid := by simp [q,encodeTuple_cons,encodeTuple_nil]
  have qBound : q.length=2*c.length+2*sid.length+2  := by simp [q,PRFMAC.length_two]
  have b' : scan (cap B) q=(c,MultiTapeTM.frame sid) := req ▸ b
  have prot := scanLast B protectedId (by unfold cap;omega)
  have bounded : protectedId.length≤cap B := by unfold cap;omega
  change (router _).run (encodeTuple [q])=PMF.pure (if sid=protectedId then [] else encodeTuple [q])
  by_cases same : sid=protectedId <;> rw [run_move] <;> simp [cross,Move.seq,Move.copy,Move.softRead,Move.literal,
    Move.equal,Move.choose,hd,inputStore,encodeTuple_single,a,b',d,prot,same,bounded] <;> (try simp [req,b,d,same]) <;> unfold cap at * <;> omega
theorem blank (B : ℕ) (sid : W) (hs : sid.length≤B) :
    (router (cross B sid).block).run []=PMF.pure [] := by
  rw [run_move] <;> simp [cross,Move.seq,Move.copy,Move.softRead,Move.literal,Move.equal,Move.choose,hd,inputStore,scan_nil,cap] <;>
    first | omega | (split <;> simp_all)
attribute [local irreducible] Machine.run Machine.andThenLin router SigncryptionVerifyRequest.machine
theorem decisions (k : Keys) (B : ℕ) (vk sid c sig : W)
    (fit : ∀ z∈[k.senderVK,k.sender.sid,k.sender.rid,Signature.paramsWord k.sp,vk,sid,c,sig],z.length≤B)
    (time : (SigncryptionCrossOpen.verifyM k.sig).time≤8*(B+1)) :
    (pre k B 1).run (encodeTuple [encodeTuple [c,sig],[]])=
      (Signature.verify k.sp k.sig k.senderVK (encodeTuple [c,k.sender.rid]) sig).map
        (fun v=>if v=[true] then encodeTuple [encodeTuple [c,k.sender.sid]] else []) ∧
    (pre k B 4).run (encodeTuple [encodeTuple [vk,sid,c,sig],[]])=
      (Signature.verify k.sp k.sig vk (encodeTuple [c,k.sender.rid]) sig).map
        (fun v=>if v=[true] ∧ sid≠k.sender.sid then encodeTuple [encodeTuple [c,sid]] else []) := by
  have sv:=fit k.senderVK (by simp);have si:=fit k.sender.sid (by simp);have ri:=fit k.sender.rid (by simp)
  have pw:=fit (Signature.paramsWord k.sp) (by simp);have kv:=fit vk (by simp);have id:=fit sid (by simp)
  have ct:=fit c (by simp);have sg:=fit sig (by simp)
  constructor
  · simp only [SigncryptionSixChannels.pre,show (1:Fin 6)≠0 by decide,ite_false,ite_true]
    rw [Machine.run_andThenLin,protectedWire B _ _ _ _ (by simp [sv,si,ct,sg]),PMF.pure_bind]
    apply SigncryptionVerifyRequest.decision _ _ _ _ _ _ _ _ _ time
    simp only [List.mem_cons,List.not_mem_nil,or_false];rintro z (rfl|rfl|rfl|rfl|rfl|rfl) <;> omega
  · simp only [SigncryptionSixChannels.pre,show (4:Fin 6)≠0 by decide,show (4:Fin 6)≠1 by decide,ite_false,ite_true]
    have hh:=SigncryptionVerifyRequest.decision (8*(B+1)) k.sp k.sig k.sender.rid vk sid c sig (by
      simp only [List.mem_cons,List.not_mem_nil,or_false];rintro z (rfl|rfl|rfl|rfl|rfl|rfl) <;> omega) time
    rw [Machine.run_andThenLin,hh,PMF.bind_map,←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support;intro v _
    by_cases accepted : v=[true] <;> simp [accepted,blank B _ si,crossWire B _ _ _ si id ct]
end Foundations.SigncryptionSixAdmission
