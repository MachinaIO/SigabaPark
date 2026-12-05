import Definitions.Def_Foundations_NonceChallengeHost
import Definitions.Def_Foundations_CBC_ChainCostP
import Definitions.Def_Foundations_MaskedNonceCBC

namespace Foundations.NonceCBCChallenge
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM
open CBCChain CBC CBCI

/-- The host supplies the IV, while the locally fixed key is written on tape 2. -/
def setup (enc : Bool) (q : BlockCipher.Params) (B : ℕ) (k : List Bool) : Prog 42 :=
  putW 2 k ⨾ pack enc q B

noncomputable def input (enc : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (k : List Bool) :=
  let B := cap p q L
  parseM [1,3,4] (setup enc q B k) B B

theorem flags (enc : Bool) (q : BlockCipher.Params) (B : ℕ) (k : List Bool) :
    (setup enc q B k).LoopFree ∧ (setup enc q B k).CoinFree :=
  ⟨⟨loopFree_putW ..,(pack_shape ..).1⟩,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,(pack_shape ..).2⟩⟩

theorem prepared (enc : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (k iv m : List Bool)
    (hk : k.length=q.keyLen) (hi : iv.length=q.blockLen) (hm : m.length≤L*q.blockLen) :
    (input enc p q L k).run (encodeTuple [Cipher.paramsWord p,iv,m]) =
      PMF.pure (state enc q k iv m []) := by
  obtain ⟨hr,hp,hpw,hk',hb,_,hL⟩ := component_bounds p q L
  have hh : (encodeTuple [Cipher.paramsWord p,iv,m]).length≤cap p q L := by rw [PRFMAC.length_three,cap];omega
  rw [input,run_parseM _ (by unfold Reserved;decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl|rfl <;> unfold cap <;> omega) hh]
  congr 1
  simp only [setup,run_seq,run_putW,cap]
  rw [pack_run _ _ _ _ (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp [ld,updApp]) hp
    (by simp [ld,updApp,hk,hk']) (by simp [ld,updApp,hi,hb]) (by simp [ld,updApp];omega) (by simp [ld,updApp]) hr]
  simp [ld,updApp]

noncomputable def mode (enc : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (k : List Bool) (G : Machine) :=
  (input enc p q L k).andThenLin (loop enc p q L (rounds q L) G)

noncomputable def impl (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (k : List Bool) (B : Impl BlockCipher.sig) :
    Impl Cipher.sig where
  machine alg := if alg=Cipher.Alg.enc then mode true p q L k (B.machine BlockCipher.Alg.enc)
    else mode false p q L k (B.machine BlockCipher.Alg.dec)
  deterministic alg ha := by
    have h : alg≠Cipher.Alg.enc := by rintro rfl;simp [Cipher.sig] at ha
    rw [if_neg h]
    apply Carry.deterministic_andThenLin
    · exact LamportEntryU.det_parse _ _ _ _ (flags ..).2
    · apply MLoop.deterministic_loopMachine _ _ _ (B.deterministic BlockCipher.Alg.dec rfl)
      · exact LamportEntryU.det_parse _ _ _ _ (step_shape ..).2
      · exact LamportEntryU.det_parse _ _ _ _ (cf_frmL ..)

theorem encrypt (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (k : List Bool) (B : Impl BlockCipher.sig)
    (hc : BlockCipher.Correct q B) (hk : k.length=q.keyLen) (iv m : List Bool) (hi : iv.length=q.blockLen)
    (hL : CTR.blocks q.blockLen m≤L) (hm : CTR.blocks q.blockLen m*q.blockLen=m.length) :
    Cipher.enc p (impl p q L k B) iv m =
      chainW (BlockCipher.enc q B k) iv (chunks q.blockLen (CTR.blocks q.blockLen m) m) := by
  unfold Cipher.enc
  rw [Glue.out1_eq_map _ _ rfl]
  change (((input true p q L k).andThenLin _).run _).map StreamCipher.dec1=_
  rw [Machine.run_andThenLin,prepared _ _ _ _ _ _ _ hk hi (hm.symm.le.trans (Nat.mul_le_mul_right _ hL)),PMF.pure_bind]
  rw [body true p q L k iv m [] hk hi (by simp) hL hm _ (eF q B k) (fun hn => hM_enc q B hc hn k hk),
    PMF.pure_map,PRFMAC.dec1_encodeTuple_single,List.nil_append,val_enc,
    chainW_det q.blockLen _ (eF q B k) (fun z _ => enc_eq_eF q B k z) _ _ (length_of_mem_chunks _ _ _ hm.le)]

def initBudget (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) :=
  let D := cap p q L
  KM*(300*(D+(pwB q).length+q.keyLen+q.blockLen+1))^2

theorem input_cost (enc : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (k : List Bool) (hk : k.length=q.keyLen) :
    (input enc p q L k).cost≤ initBudget p q L := by
  apply (cost_parseM_le _ (flags ..).1 _ _).trans
  unfold initBudget
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  cases enc <;> simp [setup,pack,pcount,pcount_putW,pcount_frmL,pcount_mvL,Prog.nop,hk] <;> omega

def factor (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) :=
  let B := cap p q L
  let A := glueBound q B
  500000*initBudget p q L*(KL*(B+L+A+A+1)^8)

theorem cost (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (k : List Bool) (B : Impl BlockCipher.sig)
    (hk : k.length=q.keyLen) :
    ((impl p q L k B).machine Cipher.Alg.enc).cost ≤ factor p q L*(B.machine BlockCipher.Alg.enc).cost^6 := by
  let G := B.machine BlockCipher.Alg.enc
  let D := cap p q L
  let A := glueBound q D
  let R := stepM true p q L
  let F := finM p q L
  let r := rounds q L
  obtain ⟨_,hs,hf⟩ := glue_cost true p q L
  have hr : r≤L := by unfold r rounds;split <;> omega
  have h : MLoop.loopC R F D r≤KL*(D+L+A+A+1)^8 := by
    apply (loopC_le ..).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    change R.cost≤A at hs
    change F.cost≤A at hf
    omega
  change ((input true p q L k).andThenLin (loop true p q L r G)).cost≤_
  calc
    _ ≤ 500000*(input true p q L k).cost*(MLoop.loopMachine G R F D r).cost := Machine.cost_andThenLin_le_mul ..
    _ ≤ 500000*initBudget p q L*(MLoop.loopC R F D r*G.cost^6) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (input_cost _ _ _ _ _ hk)) (MLoop.cost_loopMachine_le_pow ..)
    _ ≤ 500000*initBudget p q L*((KL*(D+L+A+A+1)^8)*G.cost^6) := by gcongr
    _ = _ := by unfold factor;dsimp [A,D,G];ring

end Foundations.NonceCBCChallenge
