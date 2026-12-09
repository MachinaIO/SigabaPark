import Definitions.Def_Foundations_CBC_ChainLoopP

/-! # CBC encryption and decryption on the explicit chaining loop -/
namespace Foundations.CBCChain
open SigabaNeo Cslib Turing CBC CBCI Glue

def rounds (q : BlockCipher.Params) (L : ℕ) := if q.blockLen=0 then 0 else L

noncomputable def mode (e : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (G : Machine) :=
  (inM e p q L).andThenLin (loop e p q L (rounds q L) G)

noncomputable def impl (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (bc : Impl BlockCipher.sig) : Impl Cipher.sig where
  machine a := if a=Cipher.Alg.enc then mode true p q L (bc.machine BlockCipher.Alg.enc)
    else mode false p q L (bc.machine BlockCipher.Alg.dec)
  deterministic a ha := by
    have h : a ≠ Cipher.Alg.enc := by rintro rfl;simp [Cipher.sig] at ha
    rw [if_neg h]
    apply Carry.deterministic_andThenLin
    · exact LamportEntryU.det_parse _ _ _ _ (init_shape false ..).2
    · apply MLoop.deterministic_loopMachine _ _ _ (bc.deterministic BlockCipher.Alg.dec rfl)
      · exact LamportEntryU.det_parse _ _ _ _ (step_shape ..).2
      · exact LamportEntryU.det_parse _ _ _ _ (GGMHM.cf_frmL ..)

theorem val_enc (f : List Bool → List Bool) (v : List Bool) (xs : List (List Bool)) :
    value true f v xs=(chainE f v xs).flatten := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih => simp [value,chainE,arg,ih]
theorem val_dec (f : List Bool → List Bool) (v : List Bool) (xs : List (List Bool)) :
    value false f v xs=(List.zipWith OTP.xorWord (xs.map f) (v::xs)).flatten := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih => simp [value,arg,ih]

theorem body (e : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ)
    (k v m a : List Bool) (hk : k.length=q.keyLen) (hv : v.length=q.blockLen) (ha : a.length≤q.blockLen)
    (hL : CTR.blocks q.blockLen m ≤ L) (hm : CTR.blocks q.blockLen m*q.blockLen=m.length)
    (G : Machine) (f : List Bool → List Bool) (hf : 0<q.blockLen → ∀ x : List Bool,x.length=q.blockLen →
      G.run (encodeTuple [pwB q,k,x])=PMF.pure (MultiTapeTM.frame (f x)) ∧ (f x).length=q.blockLen) :
    (loop e p q L (rounds q L) G).run (state e q k v m a) =
      PMF.pure (encodeTuple [a++value e f v (chunks q.blockLen (CTR.blocks q.blockLen m) m)]) := by
  let xs := chunks q.blockLen (CTR.blocks q.blockLen m) m
  have hl : xs.length=CTR.blocks q.blockLen m := length_chunks ..
  have hmul := Nat.mul_le_mul_right q.blockLen hL
  have hg : Good q.blockLen L ⟨v,xs,a⟩ := ⟨hv,hl.le.trans hL,
    length_of_mem_chunks _ _ _ hm.le,by change a.length+xs.length*q.blockLen≤_;rw [hl,Nat.add_mul];omega⟩
  have ht : xs.length ≤ rounds q L := by
    rw [hl]; unfold rounds; split
    · rename_i hz; simp [CTR.blocks,hz]
    · exact hL
  have hn : 0<rounds q L → 0<q.blockLen := by unfold rounds;split <;> omega
  simpa only [word,show xs.flatten=m from flatten_chunks _ _ _ hm] using
    loop_run e p q L _ k hk G f hf hn ⟨v,xs,a⟩ hg ht

theorem law (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (bc : Impl BlockCipher.sig) (hc : BlockCipher.Correct q bc)
    (hkey : p.keyLen=q.keyLen) (hv : ∀ m,Cipher.IsMsg p m → CTR.blocks q.blockLen m ≤ L)
    (hd : ∀ m,Cipher.IsMsg p m → CTR.blocks q.blockLen m*q.blockLen=m.length) :
    IsCBCImpl p q bc (impl p q L bc) := by
  intro k hk
  have hk' := hk.trans hkey
  have hlen (m : List Bool) (h : Cipher.IsMsg p m) : m.length ≤ L*q.blockLen := (hd m h).symm.le.trans (Nat.mul_le_mul_right _ (hv m h))
  constructor
  · intro m hm
    unfold Cipher.enc
    rw [out1_eq_map _ _ rfl]
    change (((inM true p q L).andThenLin (loop true p q L _ _)).run _).map StreamCipher.dec1=_
    rw [Machine.run_andThenLin,enc_in p q L k m hk' (hlen _ hm),PMF.bind_map,PMF.map_bind,encLaw]
    apply Probability.PMF.bind_congr_on_support
    intro x hx
    have hx' := BitString.length_of_mem_support_uniformList hx
    simp only [Function.comp_apply]
    rw [body true p q L k x m x hk' hx' hx'.le (hv m hm) (hd m hm) _ (eF q bc k)
      (fun hn => hM_enc q bc hc hn k hk'),PMF.pure_map,PRFMAC.dec1_encodeTuple_single,val_enc,
      chainW_det q.blockLen _ (eF q bc k) (fun z _ => enc_eq_eF q bc k z) _ _
        (length_of_mem_chunks _ _ _ (hd _ hm).le),PMF.pure_map]
  · intro x m hx hm
    unfold Cipher.dec
    rw [out1_eq_map _ _ rfl]
    change (((inM false p q L).andThenLin (loop false p q L _ _)).run _).map StreamCipher.dec1=_
    rw [Machine.run_andThenLin,dec_in p q L k x m hk' hx (hlen _ hm),PMF.pure_bind,
      body false p q L k x m [] hk' hx (by simp) (hv m hm) (hd m hm) _ (dF q bc k)
        (fun hn => hM_dec q bc hc hn k hk'),PMF.pure_map,PRFMAC.dec1_encodeTuple_single,val_dec,
      List.nil_append,decLaw,decChain_det q.blockLen _ (dF q bc k) (fun z _ => dec_eq_dF q bc k z) _ _
        (length_of_mem_chunks _ _ _ (hd _ hm).le)]

end Foundations.CBCChain
