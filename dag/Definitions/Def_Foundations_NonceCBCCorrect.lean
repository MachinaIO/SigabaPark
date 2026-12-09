import Definitions.Def_Foundations_NonceCBCCipher

set_option maxHeartbeats 600000

namespace Foundations.NonceCBCCorrect
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CBCChain CBC CBCI
open NonceSealTape (W)

theorem dec (s : ℕ) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params) (L : ℕ)
    (I : Impl PRF.sig) (B : Impl BlockCipher.sig) (hw : PRF.WellFormed F I) (hc : BlockCipher.Correct q B)
    (ho : F.outLen=q.blockLen) (a k m v : W) (ha : a.length=F.keyLen) (hk : k.length=q.keyLen)
    (hv : v.length=F.inLen) (ml : CTR.blocks q.blockLen m≤L) (md : CTR.blocks q.blockLen m*q.blockLen=m.length) :
    NonceCipher.dec (NonceCBCKeyWire.params s F q E) (NonceCBCCipher.impl s F q E L I B) (a++k) m v =
      decChain (BlockCipher.dec q B k) (NonceDerivedCipher.key F I a v) (chunks q.blockLen (CTR.blocks q.blockLen m) m) := by
  rw [NonceCipher.dec,Glue.out1_eq_map _ _ rfl]
  change ((NonceCBCCipher.mode s F q E L false (I.machine PRF.Alg.eval) (B.machine BlockCipher.Alg.dec)).run _).map StreamCipher.dec1=_
  rw [NonceCBCCipher.run s F q E L false I (B.machine BlockCipher.Alg.dec) (dF q B k) hw ho a k m v ha hk hv ml md
    (fun hn => hM_dec q B hc hn k hk),PMF.pure_map,PRFMAC.dec1_encodeTuple_single,val_dec,
    decChain_det q.blockLen _ (dF q B k) (fun z _ => dec_eq_dF q B k z) _ _ (length_of_mem_chunks _ _ _ md.le)]

theorem point (s : ℕ) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params) (L : ℕ)
    (I : Impl PRF.sig) (B : Impl BlockCipher.sig) (hf : PRF.WellFormed F I) (hc : BlockCipher.Correct q B)
    (ho : F.outLen=q.blockLen) (ml : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m≤L)
    (md : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m*q.blockLen=m.length) :
    ∀ key m v : W, key.length=F.keyLen+q.keyLen → Cipher.IsMsg E m → v.length=F.inLen →
      NonceCipher.decryptLaw (NonceCBCKeyWire.params s F q E) (NonceCBCCipher.impl s F q E L I B) key m v=PMF.pure m := by
  intro key m v hk hm hv
  change key.length=F.keyLen+q.keyLen at hk
  let a := key.take F.keyLen
  let k := key.drop F.keyLen
  have ha : a.length=F.keyLen := by simp [a,hk]
  have hK : k.length=q.keyLen := by simp [k,hk]
  have splitKey : key=a++k := (List.take_append_drop ..).symm
  let iv := NonceDerivedCipher.key F I a v
  let n := q.blockLen
  have hi : iv.length=n := (NonceDerivedCipher.key_len F I hf a v ha hv).trans ho
  let xs := chunks n (CTR.blocks n m) m
  have hch : ∀ x∈xs,x.length=n := length_of_mem_chunks _ _ _ (md m hm).le
  have hflat : xs.flatten=m := flatten_chunks n _ m (md m hm)
  let f := eF q B k
  have hg (x : W) (_ : x.length=n) : BlockCipher.enc q B k x=PMF.pure (f x) := enc_eq_eF .. 
  have he (x : W) (hx : x.length=n) : (f x).length=n :=
    (hc k x hK hx).1 (f x) (by rw [hg _ hx];simp)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := chainE_spec n _ (BlockCipher.dec q B k) f hg he
    (fun x hx => dec_enc q B hc k x (f x) hK hx (hg x hx)) xs iv hch hi
  let ys := chainE f iv xs
  have hcLen : ys.flatten.length=m.length := (length_flatten_of n ys h₂).trans (by rw [h₃,length_chunks];exact md m hm)
  have blocks : CTR.blocks n ys.flatten=ys.length := by
    change ys.flatten.length / n = ys.length
    rw [hcLen,h₃];exact (length_chunks ..).symm
  let P := NonceCBCKeyWire.params s F q E
  let M := NonceCBCCipher.impl s F q E L I B
  have hm' : Cipher.IsMsg E ys.flatten := by change ys.flatten.length∈E.msgLens;rw [hcLen];exact hm
  have henc : NonceCipher.enc P M (a++k) m v = PMF.pure ys.flatten :=
    (NonceCBCCipher.enc s F q E L I B hf hc ho a k m v ha hK hv (ml m hm) (md m hm)).trans h₁
  have hcxs : chunks n (CTR.blocks n ys.flatten) ys.flatten = ys :=
    (congrArg (fun t => chunks n t ys.flatten) blocks).trans (chunks_flatten n ys h₂)
  have hdec : NonceCipher.dec P M (a++k) ys.flatten v = PMF.pure m :=
    (dec s F q E L I B hf hc ho a k ys.flatten v ha hK hv (ml _ hm') (md _ hm')).trans
      ((congrArg (decChain (BlockCipher.dec q B k) iv) hcxs).trans (h₄.trans (congrArg PMF.pure hflat)))
  have total : NonceCipher.decryptLaw P M (a++k) m v = PMF.pure m :=
    (congrArg (fun D : PMF W => D.bind (fun c => NonceCipher.dec P M (a++k) c v)) henc).trans
      ((PMF.pure_bind _ _).trans hdec)
  have whole : NonceCipher.decryptLaw P M key m v = PMF.pure m := (congrArg (fun key' => NonceCipher.decryptLaw P M key' m v) splitKey).trans total
  exact whole

private theorem of_point (P : NonceCipher.Params) (M : Impl NonceCipher.sig)
    (hp : ∀ k m v : W, k.length=P.keyLen → NonceCipher.IsMsg P m → v.length=P.nonceLen →
      NonceCipher.decryptLaw P M k m v=PMF.pure m) : NonceCipher.Correct P M := by
  intro k m v hk hm hv
  rw [hp k m v hk hm hv, PMF.pure_apply_self]

theorem correct (s : ℕ) (F : PRF.Params) (q : BlockCipher.Params) (E : Cipher.Params) (L : ℕ)
    (I : Impl PRF.sig) (B : Impl BlockCipher.sig) (hf : PRF.WellFormed F I) (hc : BlockCipher.Correct q B)
    (ho : F.outLen=q.blockLen) (ml : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m≤L)
    (md : ∀ m,Cipher.IsMsg E m → CTR.blocks q.blockLen m*q.blockLen=m.length) :
    NonceCipher.Correct (NonceCBCKeyWire.params s F q E) (NonceCBCCipher.impl s F q E L I B) := by
  exact of_point _ _ (point s F q E L I B hf hc ho ml md)

end Foundations.NonceCBCCorrect
