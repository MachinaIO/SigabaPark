import Definitions.Def_Foundations_RevocationTreeCipherCall

/-!
# Costed broadcast machine calls
Boneh–Shoup v0.6, §5.6. These schedules run the compiled machines and record
the sum of their clocks. They count key sampling and every executed cipher
call on the sender, and header selection and the combined decryption machine
on the receiver. The schedule uses mathematical framing and key access: the
meter is explicitly a sum of submachine clocks.
-/

namespace Foundations.RevocationTree.Calls
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Call Receiver

noncomputable def wrapping (p : Cipher.Params) (I : Impl Cipher.sig) (keys : Word → Word)
    (k : Word) : List Word → PMF (Header × ℕ)
  | [] => PMF.pure ([],0)
  | u :: us =>
    let E := single (I.machine Cipher.Alg.enc)
    (E.run (encodeTuple [Cipher.paramsWord p,keys u,k])).bind fun c =>
      (wrapping p I keys k us).map fun z => ((u,c)::z.1,E.time+z.2)

theorem wrapping_law (p : Cipher.Params) (I : Impl Cipher.sig) (keys : Word → Word)
    (k : Word) (us : List Word) :
    wrapping p I keys k us = (wrap p I keys k us).map fun hdr =>
      (hdr,us.length*(single (I.machine Cipher.Alg.enc)).time) := by
  induction us with
  | nil => simp [wrapping,wrap,PMF.pure_map]
  | cons u us ih =>
    simp only [wrapping,encrypt_run,wrap,PMF.map_bind,ih,PMF.map_comp,List.length_cons,Nat.succ_mul]
    congr 1
    funext c
    simp [Function.comp_def,Nat.add_comm]

noncomputable def senderTime (q : Cipher.Params) (I J : Impl Cipher.sig) (n : ℕ) :=
  (Setup.bits q.keyLen).time+n*(single (I.machine Cipher.Alg.enc)).time+(single (J.machine Cipher.Alg.enc)).time

noncomputable def send (h : ℕ) (f : Leaf h → Bool) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) (keys : Word → Word) (m : Word) : PMF (Ciphertext × ℕ) :=
  ((Setup.bits q.keyLen).run []).bind fun k =>
    (wrapping p I keys k (cover h f)).bind fun z =>
      let E := single (J.machine Cipher.Alg.enc)
      (E.run (encodeTuple [Cipher.paramsWord q,k,m])).map fun body =>
        ((z.1,body),(Setup.bits q.keyLen).time+z.2+E.time)

theorem send_law (h : ℕ) (f : Leaf h → Bool) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) (keys : Word → Word) (m : Word) :
    send h f p q I J keys m = (encrypt h f p q I J keys m).map fun ct =>
      (ct,senderTime q I J (cover h f).length) := by
  simp only [send,Setup.bits_run,wrapping_law,encrypt_run,encrypt,PMF.map_bind,PMF.bind_map,
    PMF.map_comp,Function.comp_def,senderTime]

def senderBound (q : Cipher.Params) (I J : Impl Cipher.sig) (n : ℕ) :=
  GGMHM.KM*(3*q.keyLen+2)^2+n*singleCost (I.machine Cipher.Alg.enc).cost+
    singleCost (J.machine Cipher.Alg.enc).cost

theorem time_le_cost (M : Machine) : M.time ≤ M.cost := Nat.le_add_right .. 

theorem sender_bound (q : Cipher.Params) (I J : Impl Cipher.sig) (n : ℕ) :
    senderTime q I J n ≤ senderBound q I J n := by
  exact Nat.add_le_add (Nat.add_le_add ((time_le_cost _).trans (Setup.bits_cost _))
    (Nat.mul_le_mul_left _ ((time_le_cost _).trans (single_cost _))))
    ((time_le_cost _).trans (single_cost _))

/-- A single public capacity for both intermediate inputs of the decryption stage. -/
def openBound (p : Cipher.Params) (I J : Impl Cipher.sig) :=
  8*((Cipher.paramsWord p).length+p.keyLen+(I.machine Cipher.Alg.enc).time+
    (I.machine Cipher.Alg.dec).time+(J.machine Cipher.Alg.enc).time+2)

noncomputable def receive (h : ℕ) (f : Leaf h → Bool) (x : Leaf h) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) (keys : Word → Word) (ct : Ciphertext) : PMF (Option Word × ℕ) :=
  let S := machine (path h x) (fieldBound h I) (cover h f).length
  (S.run (entries ct.1)).bind fun hit =>
    if hit = [] then PMF.pure (none,S.time)
    else
      let fields := decodeTuple 2 hit
      let D := openM q I J (openBound p I J)
      (D.run (request p (keys (fields.getD 0 [])) (fields.getD 1 []) ct.2)).map fun m =>
        (some m,S.time+D.time)

noncomputable def receiverTime (h : ℕ) (f : Leaf h → Bool) (x : Leaf h) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) (ct : Ciphertext) :=
  (machine (path h x) (fieldBound h I) (cover h f).length).time +
    if (ct.1.find? fun z => decide (z.1 <+: path h x)).isSome then (openM q I J (openBound p I J)).time else 0

theorem enc_size (p : Cipher.Params) (I : Impl Cipher.sig) (key msg ct : Word)
    (hc : ct ∈ (Cipher.enc p I key msg).support) : ct.length ≤ (I.machine Cipher.Alg.enc).time := by
  rw [← encrypt_run,single_run] at hc
  obtain ⟨raw,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hc
  exact (ElGamalM.length_dec1_le raw).trans (ElGamalM.length_le_time_of_mem _ _ _ hr)

theorem receive_law (h : ℕ) (f : Leaf h → Bool) (x : Leaf h) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) (keys : Word → Word) (hk : ∀ u, (keys u).length = p.keyLen)
    (m : Word) (ct : Ciphertext) (hc : ct ∈ (encrypt h f p q I J keys m).support) :
    receive h f x p q I J keys ct = (decrypt (path h x) p q I J keys ct).map fun out =>
      (out,receiverTime h f x p q I J ct) := by
  rw [receive,from_encrypt h f _ p q I J keys m ct hc,PMF.pure_bind]
  obtain ⟨k,_,hs⟩ := (PMF.mem_support_bind_iff ..).mp hc
  obtain ⟨hdr,hheader,hs'⟩ := (PMF.mem_support_bind_iff ..).mp hs
  obtain ⟨body,hbody,rfl⟩ := (PMF.mem_support_map_iff ..).mp hs'
  have hb := enc_size q J k m body hbody
  simp only [decrypt,receiverTime]
  cases hf : hdr.find? (fun z => decide (z.1 <+: path h x)) with
  | none => simp [answer,PMF.pure_map]
  | some z =>
    obtain ⟨u,c⟩ := z
    have hw := (wrap_support p I keys k (cover h f) hdr hheader).2 (u,c) (List.mem_of_find?_eq_some hf)
    have hl := enc_size p I (keys u) k c hw
    have hn : (request p (keys u) c body).length ≤ openBound p I J := by
      simp [request,encodeTuple_cons,encodeTuple_nil,length_frame,openBound,hk]
      omega
    have hd : 2*(I.machine Cipher.Alg.dec).time + 2*body.length+2 ≤ openBound p I J := by
      unfold openBound
      omega
    have dne : encodeTuple [u,c] ≠ [] := by
      rw [encodeTuple_cons]
      cases u <;> simp [frame_nil,frame_cons]
    have dtuple : decodeTuple 2 (encodeTuple [u,c]) = [u,c] := decodeTuple_encodeTuple [u,c]
    simp [answer,dne,dtuple,open_run p q I J (keys u) c body _ hn hd,PMF.map_bind,
      PMF.map_comp,Function.comp_def]

end Foundations.RevocationTree.Calls
