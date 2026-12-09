import Definitions.Def_Foundations_SaltedVerificationTape
import Definitions.Def_Foundations_CRHF

/-! # Salted signers and verifiers using the native keyed TCR hash

The hash adapter packs the TCR parameters and places its salt and message in
the order of the native primitive. Its single-output decoder handles malformed
raw machine words. The signer and verifier use the same deterministic digest. -/
namespace Foundations.NativeSaltedSignature
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog TDFExchange CSM
open SaltedSignatureTape (W)

def route (b : ℕ) (pw : W) : Move (cap b) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 5 pw).seq <| (Move.write 1 5 (by decide)).seq <|
  (Move.write 1 4 (by decide)).seq (Move.write 1 3 (by decide))

noncomputable def evaluator (q : TCRHash.Params) (h : Impl TCRHash.sig) (b : ℕ) :=
  (router (route b (TCRHash.paramsWord q)).block).andThenLin (RevocationTree.Call.single (h.machine TCRHash.Alg.hash))

theorem evaluate (q : TCRHash.Params) (h : Impl TCRHash.sig) (b : ℕ) (m r : W)
    (hp : (TCRHash.paramsWord q).length≤b) (hm : m.length≤b) (hr : r.length≤b) :
    (evaluator q h b).run (encodeTuple [m,r]) = TCRHash.hash q h r m := by
  have arrange : (router (route b (TCRHash.paramsWord q)).block).run (encodeTuple [m,r]) =
      PMF.pure (encodeTuple [TCRHash.paramsWord q,r,m]) := by
    rw [run_move]
    · simp [route,Move.seq,Move.read,Move.write,Move.literal,inputStore,encodeTuple_cons,encodeTuple_nil,
        peel_frame,peel_single,List.append_assoc]
    · simp [cap,GGM.length_encodeTuple'];omega
    · simp [route,Move.seq,Move.read,Move.write,Move.literal,inputStore,encodeTuple_cons,encodeTuple_nil,
        peel_frame,peel_single,List.append_assoc,cap];omega
  rw [evaluator,Machine.run_andThenLin,arrange,PMF.pure_bind,RevocationTree.Call.single_run,
    TCRHash.hash,Glue.out1_eq_map h TCRHash.Alg.hash rfl]

theorem pointMass (q : TCRHash.Params) (h : Impl TCRHash.sig) (r m : W) :
    ∃ d, TCRHash.hash q h r m = PMF.pure d := by
  obtain ⟨raw,hr⟩ := CarterWegmanPoly.run_pure (h.machine TCRHash.Alg.hash)
    (h.deterministic TCRHash.Alg.hash rfl) (encodeTuple [TCRHash.paramsWord q,r,m])
  exact ⟨StreamCipher.dec1 raw,by rw [TCRHash.hash,Glue.out1_eq_map h TCRHash.Alg.hash rfl,hr,PMF.pure_map]⟩

noncomputable def digest (q : TCRHash.Params) (h : Impl TCRHash.sig) (r m : W) :=
  Classical.choose (pointMass q h r m)

def hashBound (b cost : ℕ) := 500000*(routeK*(b+1)^4)*RevocationTree.Call.singleCost cost

theorem hashCost (q : TCRHash.Params) (h : Impl TCRHash.sig) (b : ℕ) :
    (evaluator q h b).cost ≤ hashBound b (h.machine TCRHash.Alg.hash).cost :=
  (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (cost_router _ (by exact of_decide_eq_true rfl))) (RevocationTree.Call.single_cost _))

def width (b cost : ℕ) := max b (hashBound b cost)

noncomputable def signer (p : Signature.Params) (s : Impl Signature.sig) (q : TCRHash.Params)
    (h : Impl TCRHash.sig) (b : ℕ) := SaltedSignatureTape.machine p s true
      (width b (h.machine TCRHash.Alg.hash).cost) q.keyLen (evaluator q h b)

noncomputable def verifier (p : Signature.Params) (s : Impl Signature.sig) (q : TCRHash.Params)
    (h : Impl TCRHash.sig) (b : ℕ) := SaltedVerificationTape.machine p s true
      (width b (h.machine TCRHash.Alg.hash).cost) (evaluator q h b)

theorem signs (p : Signature.Params) (s : Impl Signature.sig) (q : TCRHash.Params)
    (h : Impl TCRHash.sig) (b : ℕ) (sk m : W) (hp : (Signature.paramsWord p).length≤b)
    (hq : (TCRHash.paramsWord q).length≤b) (hk : q.keyLen≤b) (hs : sk.length≤b) (hm : m.length≤b) :
    (signer p s q h b).run (encodeTuple [m,sk]) =
      (RandomizedDigestSign.sign p s (digest q h) q.keyLen sk m).map fun z => encodeTuple [z.1,z.2] := by
  have le : b ≤ width b (h.machine TCRHash.Alg.hash).cost := Nat.le_max_left ..
  apply SaltedSignatureTape.ordinary _ _ _ _ _ _ _ _ _ (hp.trans le) (hk.trans le) (hm.trans le) (hs.trans le)
    ((Nat.le_add_right ..).trans ((hashCost q h b).trans (Nat.le_max_right ..)))
  intro r hr
  rw [evaluate q h b m r hq hm (hr.le.trans hk)]
  exact Classical.choose_spec (pointMass q h r m)

theorem verifies (p : Signature.Params) (s : Impl Signature.sig) (q : TCRHash.Params)
    (h : Impl TCRHash.sig) (b : ℕ) (pk m sig r : W) (hp : (Signature.paramsWord p).length≤b)
    (hq : (TCRHash.paramsWord q).length≤b) (hk : pk.length≤b) (hs : sig.length≤b)
    (hm : m.length≤b) (hr : r.length≤b) :
    (verifier p s q h b).run (encodeTuple [pk,m,sig,r]) = RandomizedDigestSign.verify p s (digest q h) pk m (sig,r) := by
  have le : b ≤ width b (h.machine TCRHash.Alg.hash).cost := Nat.le_max_left ..
  have eval := (evaluate q h b m r hq hm hr).trans (Classical.choose_spec (pointMass q h r m))
  exact SaltedVerificationTape.law p s true _ _ (digest q h) _ _ _ _ eval (hp.trans le) (hk.trans le)
    (hm.trans le) (hs.trans le) (hr.trans le) ((Nat.le_add_right ..).trans ((hashCost q h b).trans (Nat.le_max_right ..)))

end Foundations.NativeSaltedSignature
