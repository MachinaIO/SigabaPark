import Definitions.Def_Foundations_CMACCallerStages
import Definitions.Def_Foundations_CBCFixedForgery
import Definitions.Def_Foundations_BlockModeBudget

/-! # CMAC with a serialized caller key and full and partial raw messages -/
namespace Foundations.CMACCallerMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM CMACDoubling BlockTagStages
open CMACStandardMachine (job zero blocks)
open CMACCallerStages (entry post)

def cap (p : Cipher.Params) (c : BlockCipher.Params) (T : ℕ) :=
  (Cipher.paramsWord p).length+(CBCI.pwB c).length+c.keyLen+c.blockLen+T+1

noncomputable def pre (p : Cipher.Params) (c : BlockCipher.Params) (r : W) (G : Machine) (T : ℕ) :=
  let B := cap p c T
  Carry.carry (parseM [1,2,3] (entry (CBCI.pwB c) c.blockLen B) (B+1) (32*B+32))
    (HashAuthMachine.decoded G) (parseM [7,4,9] (post r (Cipher.paramsWord p) c.blockLen T B) (B+1) (32*B+32)) (32*B+32)

theorem pre_law (p : Cipher.Params) (c : BlockCipher.Params) (r k : W) (G : Machine) (T : ℕ)
    (q seed : W) (hk : k.length=c.keyLen) (hn : 0<c.blockLen) (hq : q.length ≤ T) (hs : seed.length=c.blockLen)
    (call : G.run (job c k)=PMF.pure (encodeTuple [seed])) :
    (pre p c r G T).run (encodeTuple [Cipher.paramsWord p,k,q])=PMF.pure (encodeTuple [Cipher.paramsWord p,k,
      CMACRawTape.code c.blockLen (keys r seed) q]) := by
  let B := cap p c T
  have b : B=(Cipher.paramsWord p).length+(CBCI.pwB c).length+c.keyLen+c.blockLen+T+1 := rfl
  have initial : (parseM [1,2,3] (entry (CBCI.pwB c) c.blockLen B) (B+1) (32*B+32)).run
      (encodeTuple [Cipher.paramsWord p,k,q])=PMF.pure (encodeTuple [job c k,q,k]) := by
    rw [run_parseM _ (by unfold Reserved;decide) _ (CMACCallerStages.entry_flags ..).1 (CMACCallerStages.entry_flags ..).2 _ _ _
      rfl (by intro z h;simp at h;rcases h with rfl|rfl|rfl <;> omega) (by simp [GGM.length_encodeTuple'];omega)]
    exact congrArg PMF.pure (CMACCallerStages.entry_run _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega))
  rw [pre,Carry.run_carry_tuple _ _ _ _ _ (job c k) [q,k] initial
    (by simp [job,zero,GGM.length_encodeTuple',cap];omega),HashAuthMachine.run_decoded,call,PMF.pure_map,
    PRFMAC.dec1_encodeTuple_single,PMF.pure_bind]
  rw [run_parseM _ (by unfold Reserved;decide) _ (CMACCallerStages.flags ..).1 (CMACCallerStages.flags ..).2 _ _ _
    rfl (by intro z h;simp at h;rcases h with rfl|rfl|rfl <;> unfold cap <;> omega) (by simp [GGM.length_encodeTuple',cap];omega)]
  exact congrArg PMF.pure (CMACCallerStages.output _ _ _ _ _ _ _ _ hn hs hq (by unfold cap;omega) (by unfold cap;omega) (by unfold cap;omega))

noncomputable def machine (p : Cipher.Params) (c : BlockCipher.Params) (r : W) (G : Machine) (T w : ℕ) :=
  (pre p c r G T).andThenLin ((CBCTagMachine.machine p c (T+c.blockLen) G).andThenLin (cut c.blockLen w))

theorem det (p : Cipher.Params) (c : BlockCipher.Params) (r : W) (G : Machine) (T w : ℕ) (hd : G.Deterministic) :
    (machine p c r G T w).Deterministic := by
  apply Carry.deterministic_andThenLin
  · apply Carry.deterministic_carry
    · exact LamportEntryU.det_parse _ _ _ _ (CMACCallerStages.entry_flags ..).2
    · exact Carry.deterministic_andThenLin _ _ hd (deterministic_boundedM _ (cf_dec1P ..) _)
    · exact LamportEntryU.det_parse _ _ _ _ (CMACCallerStages.flags ..).2
  · exact Carry.deterministic_andThenLin _ _ (CBCFixedForgery.det _ _ _ _ hd)
      (LamportEntryU.det_parse _ _ _ _ (cut_flags ..).2)

theorem law (p : Cipher.Params) (c : BlockCipher.Params) (r k : W) (G : Machine) (T w : ℕ)
    (hk : k.length=c.keyLen) (hn : 0<c.blockLen) (f : W → W)
    (hf : ∀ x : W,x.length=c.blockLen → G.run (encodeTuple [CBCI.pwB c,k,x]) =
      PMF.pure (MultiTapeTM.frame (f x)) ∧ (f x).length=c.blockLen) (q : W) (hq : q.length ≤ T) :
    let seed := f (zero c.blockLen)
    (machine p c r G T w).run (encodeTuple [Cipher.paramsWord p,k,q]) = PMF.pure (encodeTuple [
      (CBCTagTape.digest f (zero c.blockLen) (blocks c.blockLen hn r seed q)).take w]) := by
  let seed := f (zero c.blockLen)
  have h0 : (zero c.blockLen).length=c.blockLen := by simp [zero]
  have hs := (hf _ h0).2
  have call : G.run (job c k)=PMF.pure (encodeTuple [seed]) := by simpa [job,encodeTuple_single,seed] using (hf _ h0).1
  have old := CMACStandardMachine.law p c r k G T w hk hn f hf q hq
  rw [CMACStandardMachine.machine,Machine.run_andThenLin,CMACStandardMachine.pre_law p c r k G T q seed hn hq hs call] at old
  rw [machine,Machine.run_andThenLin,pre_law p c r k G T q seed hk hn hq hs call]
  exact old

end Foundations.CMACCallerMachine
