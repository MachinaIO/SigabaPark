import Definitions.Def_Foundations_GaloisRoundPacket
import Definitions.Def_Foundations_LinearSigma_Plumbing

/-! Authenticate the submitted ciphertext without encrypting it. Preserve the private hash key. -/
namespace Foundations.GaloisVerifyReply
open ElGamalM
open SigabaNeo Cslib Turing Tape Tape.Prog GGMHM GlueP CSM TDFExchange
open GaloisRuntimeStream (W)
open GaloisConcreteField GaloisBlockQueries GaloisLengths GaloisHashedIV GaloisSerializedDigest GaloisAdaptiveDomains
def packet (N : ℕ) : Move (cap N) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 7 4).seq <|
  (Move.write 8 4 (by decide)).seq <|
  (Move.write 8 5 (by decide)).seq <|
  (Move.write 8 6 (by decide)).seq <|
  (Move.write 8 3 (by decide)).seq <|
  (Move.write 1 8 (by decide)).seq <|
  (Move.write 1 9 (by decide)).seq <|
  (Move.write 1 7 (by decide))
noncomputable def compute (N B t : ℕ) :=
  (router (packet N).block).andThenLin (Carry.onFirst (GaloisTagDispatch.machine B t) (cap N))
theorem computeLaw (N B t : ℕ) (reply key ad msg claim : W) (hr : reply.length≤N) (hk : key.length≤N)
    (ha : ad.length≤N) (hm : msg.length≤N) (hc : claim.length≤N) :
    (compute N B t).run (encodeTuple [reply,key,ad,msg,claim])=
      ((GaloisTagDispatch.machine B t).run (encodeTuple [key,ad,msg,reply])).map (fun w => encodeTuple [w,claim,key]) := by
  have perm : (router (packet N).block).run (encodeTuple [reply,key,ad,msg,claim]) =
      PMF.pure (encodeTuple [encodeTuple [key,ad,msg,reply],claim,key]) := by
    rw [run_move]
    · simp [packet,Move.read,Move.write,Move.copy,Move.seq,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
    · simp [GGM.length_encodeTuple',cap];omega
    · simp [packet,Move.read,Move.write,Move.copy,Move.seq,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega
  rw [compute,Machine.run_andThenLin,perm,PMF.pure_bind,encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by
    simp [cap,length_frame,GGM.length_encodeTuple'];omega)]
  rfl

def checkP (D : ℕ) : Prog 42 := .prim (.eq 1 2 4) ⨾ frmL 41 (D+1) [4,3]
noncomputable def checkM (D : ℕ) := parseM [1,2,3] (checkP D) (D+2) (6*D+3)
theorem checked (D : ℕ) (tag claim key : W) (ht : tag.length≤D) (hc : claim.length≤D) (hk : key.length≤D) :
    (checkM D).run (encodeTuple [tag,claim,key])=PMF.pure (encodeTuple [[decide (tag=claim)],key]) := by
  have h : (checkP D).LoopFree ∧ (checkP D).CoinFree := ⟨⟨trivial,lf_frmL ..⟩,Bool.and_eq_true_iff.mpr ⟨rfl,cf_frmL ..⟩⟩
  rw [checkM,run_parseM _ (by unfold Reserved;decide) _ h.1 h.2 _ _ _ rfl
    (by simp;omega) (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  rw [checkP,run_seq,run_prim,run_frmL_full 41 (D+1) [4,3] _ (by decide) (by decide) (by simp [ld,updApp,Prim.apply];omega)]
  simp [ld,updApp,Prim.apply,clrL]
noncomputable def machine (N B t : ℕ) := (compute N B t).andThenLin (checkM (N+(GaloisTagDispatch.machine B t).time))
theorem law (N B t : ℕ) (reply key ad msg claim : W) (hr : reply.length≤N) (hk : key.length≤N)
    (ha : ad.length≤N) (hm : msg.length≤N) (hc : claim.length≤N) :
    (machine N B t).run (encodeTuple [reply,key,ad,msg,claim])=
      ((GaloisTagDispatch.machine B t).run (encodeTuple [key,ad,msg,reply])).map
        (fun tag => encodeTuple [[decide (tag=claim)],key]) := by
  rw [machine,Machine.run_andThenLin,computeLaw N B t reply key ad msg claim hr hk ha hm hc,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro t' ht
  exact checked _ t' claim key ((ElGamalM.length_le_time_of_mem _ _ _ ht).trans (Nat.le_add_left ..)) (by omega) (by omega)
end Foundations.GaloisVerifyReply
