import Definitions.Def_Foundations_NonceCBCKeyWire

namespace Foundations.NonceCBCCipher
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM RevocationTree CBCChain CBC CBCI
open NonceSealTape (W)
open NonceCBCKeyWire (params prep packM)

noncomputable def mode (s : ℕ) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params) (L : ℕ)
    (enc : Bool) (I G : Machine) :=
  let N := NonceCBCKeyWire.width (params s F q E) F q L
  Carry.carry (prep (PRF.paramsWord F) F.keyLen N) (Call.single I)
    ((packM enc E q L).andThenLin (loop enc E q L (rounds q L) G)) N

private theorem detP (P : Prog 42) (hc : P.CoinFree) (n : ℕ) : (GGMHM.pM P n).Deterministic :=
  Kit.deterministic_machineC (.prog P) hc _ _ _

theorem deterministic (s : ℕ) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params) (L : ℕ)
    (enc : Bool) (I G : Machine) (hi : I.Deterministic) (hg : G.Deterministic) :
    (mode s F q E L enc I G).Deterministic := by
  apply Carry.deterministic_carry
  · exact LamportEntryU.det_parse _ _ _ _ (NonceCBCKeyWire.shape ..).2
  · apply Carry.deterministic_andThenLin _ _ hi
    exact detP _ (ElGamalM.cf_dec1P ..) _
  · apply Carry.deterministic_andThenLin
    · exact LamportEntryU.det_parse _ _ _ _ (pack_shape ..).2
    · apply MLoop.deterministic_loopMachine _ _ _ hg
      · exact LamportEntryU.det_parse _ _ _ _ (step_shape ..).2
      · exact LamportEntryU.det_parse _ _ _ _ (cf_frmL ..)

noncomputable def impl (s : ℕ) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params) (L : ℕ)
    (I : Impl PRF.sig) (B : Impl BlockCipher.sig) : Impl NonceCipher.sig where
  machine a := mode s F q E L (decide (a=NonceCipher.Alg.enc)) (I.machine PRF.Alg.eval) (B.machine a)
  deterministic a _ := deterministic _ _ _ _ _ _ _ _ (I.deterministic _ rfl) (B.deterministic a (by unfold BlockCipher.sig;split <;> rfl))

theorem run (s : ℕ) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params) (L : ℕ)
    (enc : Bool) (I : Impl PRF.sig) (G : Machine) (f : W → W)
    (hw : PRF.WellFormed F I) (ho : F.outLen=q.blockLen) (a k m v : W)
    (ha : a.length=F.keyLen) (hk : k.length=q.keyLen) (hv : v.length=F.inLen)
    (ml : CTR.blocks q.blockLen m≤L) (md : CTR.blocks q.blockLen m*q.blockLen=m.length)
    (hg : 0<q.blockLen → ∀ x : W, x.length=q.blockLen →
      G.run (encodeTuple [pwB q,k,x])=PMF.pure (MultiTapeTM.frame (f x)) ∧ (f x).length=q.blockLen) :
    let p := params s F q E
    (mode s F q E L enc (I.machine PRF.Alg.eval) G).run (encodeTuple [NonceCipher.paramsWord p,a++k,m,v]) =
      PMF.pure (encodeTuple [value enc f (NonceDerivedCipher.key F I a v) (chunks q.blockLen (CTR.blocks q.blockLen m) m)]) := by
  intro p
  let N := NonceCBCKeyWire.width p F q L
  let iv := NonceDerivedCipher.key F I a v
  have hm := md.symm.le.trans (Nat.mul_le_mul_right q.blockLen ml)
  have h₁ : (encodeTuple [NonceCipher.paramsWord p,a++k,m,v]).length≤N := by simp [N,NonceCBCKeyWire.width,GGM.length_encodeTuple',ha,hk,hv];omega
  have h₂ : (encodeTuple [PRF.paramsWord F,a,v]).length≤N := by simp [N,NonceCBCKeyWire.width,GGM.length_encodeTuple',ha,hv];omega
  have h₃ : (encodeTuple [encodeTuple [PRF.paramsWord F,a,v],k,m]).length≤N := by simp [N,NonceCBCKeyWire.width,GGM.length_encodeTuple',ha,hk,hv];omega
  have hkey : (Call.single (I.machine PRF.Alg.eval)).run (encodeTuple [PRF.paramsWord F,a,v])=PMF.pure iv :=
    (PRFOutputBlocks.Generator.evaluator_run F I a v).trans (CTRI.eval_eq_outF ..)
  have hi : iv.length=q.blockLen := (NonceDerivedCipher.key_len F I hw a v ha hv).trans ho
  rw [mode,Carry.run_carry_tuple _ _ _ _ _ _ [k,m] (NonceCBCKeyWire.prelaw _ _ _ _ _ _ _ _ ha h₁ h₂) h₃,
    hkey,PMF.pure_bind,Machine.run_andThenLin,NonceCBCKeyWire.pack_law enc E q L iv k m hk hi hm,PMF.pure_bind,
    body enc E q L k iv m [] hk hi (by simp) ml md G f hg,List.nil_append]

theorem enc (s : ℕ) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params) (L : ℕ)
    (I : Impl PRF.sig) (B : Impl BlockCipher.sig) (hw : PRF.WellFormed F I) (hc : BlockCipher.Correct q B)
    (ho : F.outLen=q.blockLen) (a k m v : W) (ha : a.length=F.keyLen) (hk : k.length=q.keyLen)
    (hv : v.length=F.inLen) (ml : CTR.blocks q.blockLen m≤L) (md : CTR.blocks q.blockLen m*q.blockLen=m.length) :
    NonceCipher.enc (params s F q E) (impl s F q E L I B) (a++k) m v =
      chainW (BlockCipher.enc q B k) (NonceDerivedCipher.key F I a v) (chunks q.blockLen (CTR.blocks q.blockLen m) m) := by
  rw [NonceCipher.enc,Glue.out1_eq_map _ _ rfl]
  change ((mode s F q E L true (I.machine PRF.Alg.eval) (B.machine BlockCipher.Alg.enc)).run _).map StreamCipher.dec1=_
  rw [run s F q E L true I (B.machine BlockCipher.Alg.enc) (eF q B k) hw ho a k m v ha hk hv ml md (fun hn => hM_enc q B hc hn k hk),
    PMF.pure_map,PRFMAC.dec1_encodeTuple_single,val_enc,chainW_det q.blockLen _ (eF q B k)
      (fun z _ => enc_eq_eF q B k z) _ _ (length_of_mem_chunks _ _ _ md.le)]

def budget (p : NonceCipher.Params) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params)
    (L f e : ℕ) :=
  let N := NonceCBCKeyWire.width p F q L
  let D := cap E q L
  let A := glueBound q D
  250000000000*NonceCBCKeyWire.preBudget (PRF.paramsWord F) F.keyLen N*
    (500000*A*(KL*(D+L+A+A+1)^8*e^6))*Carry.onFirstFactor N*Call.singleCost f

theorem cost (s : ℕ) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params) (L : ℕ)
    (e : Bool) (I G : Machine) :
    (mode s F q E L e I G).cost≤budget (params s F q E) F q E L I.cost G.cost := by
  let D := cap E q L
  let A := glueBound q D
  let r := rounds q L
  let R := stepM e E q L
  let H := finM E q L
  obtain ⟨_,hs,hf⟩ := glue_cost e E q L
  have hr : r≤L := by unfold r rounds;split <;> omega
  have hl : MLoop.loopC R H D r≤KL*(D+L+A+A+1)^8 := by
    apply (loopC_le ..).trans; apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    change R.cost≤A at hs
    change H.cost≤A at hf
    omega
  have hloop : (loop e E q L r G).cost≤KL*(D+L+A+A+1)^8*G.cost^6 :=
    (MLoop.cost_loopMachine_le_pow ..).trans (Nat.mul_le_mul_right _ hl)
  apply (Carry.cost_carry_le ..).trans
  unfold budget Carry.carryFactor
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (NonceCBCKeyWire.pre_cost ..))
    ((Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (NonceCBCKeyWire.pack_cost ..)) hloop)))) (Call.single_cost ..)

end Foundations.NonceCBCCipher
