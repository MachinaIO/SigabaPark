import Definitions.Def_Foundations_SaltedSignatureTape

/-! # Tape verification for both salted signature constructions

The wire fields are the public key, message, base signature and salt.
The first stage hashes the supplied message and salt. The second stage
assembles the ordinary or enhanced signed payload and calls the base verifier.
Its output undergoes the same one-word decoding as the primitive verifier. -/
namespace Foundations.SaltedVerificationTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib CSM TDFExchange
open LinearSigma.Generic (stage stage_run charge cost_stage)
open SaltedSignatureTape (W payload)

def beginRoute (b : ℕ) : Move (cap b) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 7 6).seq <|
  (Move.write 8 4 (by decide)).seq <| (Move.write 8 7 (by decide)).seq <|
  (Move.write 1 8 (by decide)).seq <| (Move.write 1 3 (by decide)).seq <|
  (Move.write 1 5 (by decide)).seq (Move.write 1 6 (by decide))

def endRoute (b : ℕ) (pw : W) (mode : Bool) : Move (cap b) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 7 pw).seq <| (Move.write 1 7 (by decide)).seq <|
  (Move.write 1 4 (by decide)).seq <|
  (if mode then (Move.write 8 6 (by decide)).seq <| (Move.write 8 3 (by decide)).seq (Move.write 1 8 (by decide))
    else Move.write 1 3 (by decide)).seq (Move.write 1 5 (by decide))

theorem beginLaw (b : ℕ) (pk m sig r : W) (hk : pk.length≤b) (hm : m.length≤b)
    (hs : sig.length≤b) (hr : r.length≤b) :
    (router (beginRoute b).block).run (encodeTuple [pk,m,sig,r]) =
      PMF.pure (encodeTuple [encodeTuple [m,r],pk,sig,r]) := by
  rw [run_move]
  · simp [beginRoute,Move.seq,Move.read,Move.copy,Move.write,inputStore,encodeTuple_cons,
      encodeTuple_nil,peel_frame,peel_single,List.append_assoc]
  · simp [cap,GGM.length_encodeTuple'];omega
  · simp [beginRoute,Move.seq,Move.read,Move.copy,Move.write,inputStore,encodeTuple_cons,
      encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap];omega

theorem endLaw (b : ℕ) (pw h pk sig r : W) (mode : Bool) (hp : pw.length≤b) (hh : h.length≤b)
    (hk : pk.length≤b) (hs : sig.length≤b) (hr : r.length≤b) :
    (router (endRoute b pw mode).block).run (encodeTuple [h,pk,sig,r]) =
      PMF.pure (encodeTuple [pw,pk,payload mode r h,sig]) := by
  rw [run_move]
  · cases mode <;> simp [endRoute,payload,Move.seq,Move.read,Move.copy,Move.literal,Move.write,inputStore,
      encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc]
  · simp [cap,GGM.length_encodeTuple'];omega
  · cases mode <;> simp [endRoute,Move.seq,Move.read,Move.copy,Move.literal,Move.write,inputStore,
      encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

noncomputable def machine (p : Signature.Params) (s : Impl Signature.sig) (mode : Bool) (b : ℕ) (H : Machine) :=
  stage b (beginRoute b) H ((router (endRoute b (Signature.paramsWord p) mode).block).andThenLin
    (RevocationTree.Call.single (s.machine Signature.Alg.verify)))

theorem law (p : Signature.Params) (s : Impl Signature.sig) (mode : Bool) (b : ℕ) (H : Machine)
    (hash : W → W → W) (pk m sig r : W) (eval : H.run (encodeTuple [m,r])=PMF.pure (hash r m))
    (hp : (Signature.paramsWord p).length≤b) (hk : pk.length≤b) (hm : m.length≤b) (hs : sig.length≤b)
    (hr : r.length≤b) (ht : H.time≤b) :
    (machine p s mode b H).run (encodeTuple [pk,m,sig,r]) =
      if mode then RandomizedDigestSign.verify p s hash pk m (sig,r)
      else EnhancedDigestSignature.verify p s hash pk m (r,sig) := by
  have hsup : hash r m ∈ (H.run (encodeTuple [m,r])).support := by simp [eval]
  have hb := (MLoop.length_le_time_of_mem_run _ _ _ hsup).trans ht
  unfold machine
  rw [stage,Machine.run_andThenLin,beginLaw b _ _ _ _ hk hm hs hr,PMF.pure_bind,Machine.run_andThenLin,
    encodeTuple_cons,Carry.run_onFirst _ _ _ (encodeTuple [pk,sig,r]) (by simp [GGM.length_encodeTuple',cap,length_frame];omega),
    eval,PMF.pure_map,PMF.pure_bind]
  change ((router (endRoute b (Signature.paramsWord p) mode).block).andThenLin _).run
    (encodeTuple [hash r m,pk,sig,r]) = _
  rw [Machine.run_andThenLin,endLaw b _ _ _ _ _ mode hp hb hk hs hr,PMF.pure_bind,RevocationTree.Call.single_run]
  cases mode <;> simp [EnhancedDigestSignature.verify,RandomizedDigestSign.verify,RandomizedDigestSign.input,
    payload,Signature.verify,Glue.out1_eq_map s Signature.Alg.verify (by decide)]

theorem cost (p : Signature.Params) (s : Impl Signature.sig) (mode : Bool) (b : ℕ) (H : Machine) :
    (machine p s mode b H).cost ≤ charge b H.cost * (500000*(routeK*(b+1)^4)*
      RevocationTree.Call.singleCost (s.machine Signature.Alg.verify).cost) := by
  apply (cost_stage b _ _ _ _ (by exact of_decide_eq_true rfl) (le_refl H.cost)).trans
  apply Nat.mul_le_mul_left
  exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (cost_router _ (by cases mode <;> exact of_decide_eq_true rfl))) (RevocationTree.Call.single_cost _))

end Foundations.SaltedVerificationTape
