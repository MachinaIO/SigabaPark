import Definitions.Def_Foundations_HashBidSalt
import Definitions.Def_Foundations_EnhancedDigestSignature
import Definitions.Def_Foundations_RevocationTreeCipherCall

/-! # Tape signers for ordinary and enhanced target-collision compression

Boneh–Shoup Theorem 13.2 and §14.1.1. Both tape machines sample a fresh
uniform salt, call a supplied hash evaluator on the message and salt, and
invoke the base signing machine once. Ordinary compression signs the framed
salt and digest. Enhanced compression signs just the digest. Both machines
return the signature followed by the salt on the output tape. -/
namespace Foundations.SaltedSignatureTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib CSM TDFExchange
abbrev W := List Bool

def payload (includeSalt : Bool) (salt digest : W) :=
  if includeSalt then encodeTuple [salt,digest] else digest

def prep (b : ℕ) (pw : W) (includeSalt : Bool) : Move (cap b) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 3 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 3 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 7 pw).seq <|
  (Move.write 8 7 (by decide)).seq <|
  (Move.write 8 4 (by decide)).seq <|
  (Move.copy 9 6).seq <|
  (if includeSalt then
      (Move.write 10 9 (by decide)).seq <| (Move.write 10 5 (by decide)).seq (Move.write 8 10 (by decide))
    else Move.write 8 5 (by decide)).seq <|
  (Move.write 1 8 (by decide)).seq (Move.write 1 6 (by decide))

theorem prepare (b : ℕ) (pw salt digest sk : W) (mode : Bool) (hp : pw.length≤b)
    (hr : salt.length≤b) (hh : digest.length≤b) (hs : sk.length≤b) :
    (router (prep b pw mode).block).run (encodeTuple [encodeTuple [digest,salt],sk]) =
      PMF.pure (encodeTuple [encodeTuple [pw,sk,payload mode salt digest],salt]) := by
  rw [run_move]
  · cases mode <;> simp [prep,payload,Move.seq,Move.read,Move.copy,Move.write,Move.literal,inputStore,
      encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc]
  · simp [GGM.length_encodeTuple',cap];omega
  · cases mode <;> simp [prep,Move.seq,Move.read,Move.copy,Move.write,Move.literal,inputStore,
      encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

noncomputable def machine (p : Signature.Params) (s : Impl Signature.sig) (mode : Bool)
    (b k : ℕ) (H : Machine) :=
  (Carry.onFirst (HashBidSalt.commit b k H) (cap b)).andThenLin
    ((router (prep b (Signature.paramsWord p) mode).block).andThenLin
      (Carry.onFirst (RevocationTree.Call.single (s.machine Signature.Alg.sign)) (cap b)))

theorem signLaw (p : Signature.Params) (s : Impl Signature.sig) (mode : Bool)
    (b k : ℕ) (H : Machine) (hash : W → W → W) (sk m : W)
    (eval : ∀ r, r.length=k → H.run (encodeTuple [m,r])=PMF.pure (hash r m))
    (hp : (Signature.paramsWord p).length≤b) (hk : k≤b) (hm : m.length≤b) (hs : sk.length≤b)
    (ht : H.time≤b) :
    (machine p s mode b k H).run (encodeTuple [m,sk]) =
      (uniformWord k).bind (fun r => (Signature.sign p s sk (payload mode r (hash r m))).map
        (fun σ => encodeTuple [σ,r])) := by
  rw [machine,Machine.run_andThenLin,encodeTuple_cons,Carry.run_onFirst _ _ m (encodeTuple [sk]) (by
    simp [cap,GGM.length_encodeTuple',length_frame];omega),HashBidSalt.law _ _ hk _ _ hm,PMF.map_bind,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  have hlen := BitString.length_of_mem_support_uniformList hr
  have hh := eval r hlen
  have hsup : hash r m ∈ (H.run (encodeTuple [m,r])).support := by simp [hh]
  have bound := (MLoop.length_le_time_of_mem_run _ _ _ hsup).trans ht
  have hArg : (encodeTuple [encodeTuple [Signature.paramsWord p,sk,payload mode r (hash r m)],r]).length ≤ cap b := by
    cases mode <;> simp [payload,GGM.length_encodeTuple',cap] <;> omega
  rw [hh,PMF.pure_map,PMF.pure_map,PMF.pure_bind,Machine.run_andThenLin]
  change ((router (prep b (Signature.paramsWord p) mode).block).run (encodeTuple [encodeTuple [hash r m,r],sk])).bind _ = _
  rw [prepare b _ _ _ _ mode hp (hlen.le.trans hk) bound hs,PMF.pure_bind,encodeTuple_cons,
    Carry.run_onFirst _ _ _ (encodeTuple [r]) (by simpa only [encodeTuple_cons] using hArg),
    RevocationTree.Call.single_run]
  simp only [Signature.sign,Glue.out1_eq_map s Signature.Alg.sign (by decide),PMF.map_comp]
  rfl

theorem ordinary (p : Signature.Params) (s : Impl Signature.sig) (b k : ℕ)
    (H : Machine) (hash : W → W → W) (sk m : W)
    (eval : ∀ r, r.length=k → H.run (encodeTuple [m,r])=PMF.pure (hash r m))
    (hp : (Signature.paramsWord p).length≤b) (hk : k≤b) (hm : m.length≤b) (hs : sk.length≤b)
    (ht : H.time≤b) :
    (machine p s true b k H).run (encodeTuple [m,sk]) =
      (RandomizedDigestSign.sign p s hash k sk m).map (fun z => encodeTuple [z.1,z.2]) := by
  rw [signLaw p s true b k H hash sk m eval hp hk hm hs ht]
  simp [RandomizedDigestSign.sign,RandomizedDigestSign.input,payload,PMF.map_bind,PMF.map_comp,Function.comp_def]

theorem enhanced (p : Signature.Params) (s : Impl Signature.sig) (b k : ℕ)
    (H : Machine) (hash : W → W → W) (sk m : W)
    (eval : ∀ r, r.length=k → H.run (encodeTuple [m,r])=PMF.pure (hash r m))
    (hp : (Signature.paramsWord p).length≤b) (hk : k≤b) (hm : m.length≤b) (hs : sk.length≤b)
    (ht : H.time≤b) :
    (machine p s false b k H).run (encodeTuple [m,sk]) =
      (EnhancedDigestSignature.sign p s hash k sk m).map (fun z => encodeTuple [z.2,z.1]) := by
  rw [signLaw p s false b k H hash sk m eval hp hk hm hs ht]
  simp [EnhancedDigestSignature.sign,payload,PMF.map_bind,PMF.map_comp,Function.comp_def]

theorem cost (p : Signature.Params) (s : Impl Signature.sig) (mode : Bool) (b k : ℕ) (H : Machine) :
    (machine p s mode b k H).cost ≤
      500000*(Carry.onFirstFactor (cap b)*(LinearSigma.Generic.charge b (GGMHM.KM*(3*k+2)^2)*
        (500000*(routeK*(b+1)^4)*(Carry.onFirstFactor (cap b)*H.cost))))*
      (500000*(routeK*(b+1)^4)*(Carry.onFirstFactor (cap b)*
        RevocationTree.Call.singleCost (s.machine Signature.Alg.sign).cost)) := by
  unfold machine
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul_left
    exact (Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (HashBidSalt.cost ..))
  · apply (Machine.cost_andThenLin_le_mul ..).trans
    apply Nat.mul_le_mul
    · exact Nat.mul_le_mul_left _ (cost_router _ (by cases mode <;> exact of_decide_eq_true rfl))
    · exact (Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (RevocationTree.Call.single_cost _))

end Foundations.SaltedSignatureTape
