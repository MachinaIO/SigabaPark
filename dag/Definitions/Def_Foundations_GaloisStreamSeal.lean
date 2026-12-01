import Definitions.Def_Foundations_GaloisTagDispatch
import Definitions.Def_Foundations_GaloisRuntimeStream

/-! Use the first returned block as mask and the remaining blocks as the payload pad.
Authenticate the ciphertext emitted by the same execution. -/
namespace Foundations.GaloisStreamSeal
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM ElGamalM
open GaloisConcreteEncoding GaloisConcreteField GaloisBlockQueries GaloisSerializedDigest GaloisPolynomial GaloisLengths
open GaloisRuntimeStream (W)
def core (N : ℕ) : Prog 42 := mvL 6 2 128 ⨾ .prim (.carry OTP.xorOp 4 2) ⨾ .prim (.copy 5 4) ⨾
  frmL 7 N [1,3,4,6] ⨾ frmL 41 (8*N+4) [7,5]
noncomputable def prep (N : ℕ) := parseM [1,2,3,4] (core N) (2*N+1) (12*N+4)
theorem shape (N : ℕ) : (core N).LoopFree ∧ (core N).CoinFree := by
  refine ⟨⟨lf_mvL ..,trivial,trivial,lf_frmL ..,lf_frmL ..⟩,?_⟩
  simp only [core,CoinFree,coinFreeB,Bool.and_eq_true_iff]
  exact ⟨cf_mvL ..,trivial,trivial,cf_frmL ..,cf_frmL ..⟩
theorem packet (N : ℕ) (key mask ad msg pad : W) (hk : key.length≤N) (hm : mask.length=128)
    (ha : ad.length≤N) (hp : pad.length≤N) (hx : msg.length≤N) (hn : 128≤N) :
    (prep N).run (encodeTuple [key,mask++pad,ad,msg])=
      PMF.pure (encodeTuple [encodeTuple [key,ad,OTP.xorWord msg pad,mask],OTP.xorWord msg pad]) := by
  rw [prep,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by simp [hm];omega) (by simp [GGM.length_encodeTuple',hm];omega)]
  let s := ld ([1,2,3,4]:List (Fin 42)) [key,mask++pad,ad,msg]
  apply congrArg PMF.pure
  change (core N).run s 41=_
  simp only [core,run_seq,run_mvL (by decide : (6:Fin 42)≠2),run_prim]
  have take : (mask++pad).take 128=mask := hm ▸ List.take_left
  have drop : (mask++pad).drop 128=pad := hm ▸ List.drop_left
  rw [run_frmL_full 7 N [1,3,4,6] _ (by decide) (by decide) (by
    simp [s,ld,updApp,Prim.apply,take,drop,length_carryOp,hk,ha,hx,hm,hn]),
    run_frmL_full 41 (8*N+4) [7,5] _ (by decide) (by decide) (by
      simp [s,ld,updApp,Prim.apply,clrL,take,drop,GGM.length_encodeTuple',length_carryOp,hm];omega)]
  simp [s,ld,updApp,Prim.apply,clrL,take,drop,OTP.xorWord]
def space (B L : ℕ) := 128*(B+L+1)
noncomputable def machine (B L t : ℕ) :=
  let N := space B L
  (prep N).andThenLin (Carry.onFirst (GaloisTagDispatch.machine B t) (32*(N+1)))
theorem encrypt (B L t u : ℕ) (hw : t+u=128) (key mask : Bits) (x : Input) (msg pad : W)
    (ha : x.ad.length≤B) (hc : x.ct.length≤B) (hp : pad.length≤128*L)
    (cipher : OTP.xorWord msg pad=bytes x.ct) :
    let tag := digest block.toEmbedding lengthBlock.toEmbedding (bits.symm key) x + bits.symm mask
    (machine B L t).run (encodeTuple [PRF.funWord key,PRF.funWord mask++pad,bytes x.ad,msg])=
      PMF.pure (encodeTuple [PRF.funWord (GaloisPrefixBound.tagPrefix t u hw tag),bytes x.ct]) := by
  intro tag
  let N := space B L
  have hl := congrArg List.length cipher
  simp only [OTP.length_xorWord,bytes_len] at hl
  have len : 128≤N ∧ (bytes x.ad).length≤N ∧ pad.length≤N ∧ msg.length≤N := by
    simp [N,space,bytes_len];omega
  let arg := encodeTuple [PRF.funWord key,bytes x.ad,bytes x.ct,PRF.funWord mask]
  have fit : (MultiTapeTM.frame arg++encodeTuple [bytes x.ct]).length≤32*(N+1) := by
    simp [arg,GGM.length_encodeTuple',length_frame,PRF.funWord_length,bytes_len,N,space];omega
  rw [machine,Machine.run_andThenLin,packet _ _ _ _ _ _ (by simpa [PRF.funWord_length] using len.1)
    (PRF.funWord_length _) len.2.1 len.2.2.1 len.2.2.2 len.1,cipher,PMF.pure_bind,encodeTuple_cons,
    Carry.run_onFirst _ _ arg _ fit,GaloisTagDispatch.compiled B t u hw key mask x ha hc,PMF.pure_map]
  rfl
def tagK := 500000*(KM*300000^2)*((KM+6*3^42*65*241)*16)
theorem cost : ∃ K : ℕ,K=500000*KM*1024^2*tagK ∧ ∀ B L t,
    (machine B L t).cost≤K*(space B L+1)^2*Carry.onFirstFactor (32*(space B L+1))*(B+1)^6*(t+1)^2 := by
  obtain ⟨_,rfl,h⟩ := GaloisTagDispatch.resource
  refine ⟨_,rfl,fun B L t => ?_⟩
  let N := space B L
  have q : (prep N).cost≤KM*(1024*(N+1))^2 := by
    apply (cost_parseM_le _ (shape ..).1 _ _).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [core,pcount,pcount_frmL,pcount_mvL];omega
  apply (Machine.cost_andThenLin_le_mul ..).trans
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ q)
    ((Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (h B t)))).trans_eq (by unfold tagK;change _=_;dsimp [N];ring)
end Foundations.GaloisStreamSeal
