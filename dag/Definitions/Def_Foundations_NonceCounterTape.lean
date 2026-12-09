import Definitions.Def_Foundations_NonceCounterWire

namespace Foundations.NonceCounterTape
open SigabaNeo Cslib CTR NonceCounterWire OTP

noncomputable def mode (p : Cipher.Params) (q : PRF.Params) (v d : ℕ) (f : Impl PRF.sig) :=
  (prep p v d).andThenLin ((CTRPad.impl p q (2^d) f).machine Cipher.Alg.dec)
noncomputable def impl (p : Cipher.Params) (q : PRF.Params) (v d : ℕ) (f : Impl PRF.sig) : Impl NonceCipher.sig where
  machine _ := mode p q v d f
  deterministic _ _ := Carry.deterministic_andThenLin _ _ (NonceCounterWire.det p v d) ((CTRPad.impl p q (2^d) f).deterministic _ rfl)

theorem law (p : Cipher.Params) (q : PRF.Params) (v d : ℕ) (f : Impl PRF.sig)
    (hf : PRF.WellFormed q f) (hk : p.keyLen=q.keyLen) (hi : d+v=q.inLen)
    (hb : ∀ m, Cipher.IsMsg p m → blocks q.outLen m ≤ 2^d)
    (hw : ∀ m, Cipher.IsMsg p m → blocks q.outLen m*q.outLen=m.length)
    (k m x : List Bool) (hK : k.length=p.keyLen) (hm : Cipher.IsMsg p m) (hx : x.length=v) :
    NonceCipher.enc (params p v) (impl p q v d f) k m x = decLaw q.inLen q.outLen (PRF.eval q f k) (iv d x) m := by
  rw [← ((CTRPad.law p q _ f hf hk hb hw) k hK).2 (iv d x) m (by simp [iv,hx,hi]) hm]
  rw [NonceCipher.enc,Cipher.dec,Glue.out1_eq_map _ _ rfl,Glue.out1_eq_map _ _ rfl]
  change PMF.map _ (((prep p v d).andThenLin _).run _) = _
  rw [Machine.run_andThenLin,prep_run _ _ _ _ _ _ hK hm hx,PMF.pure_bind]

theorem same (p : Cipher.Params) (q : PRF.Params) (v d : ℕ) (f : Impl PRF.sig) (k m x : List Bool) :
    NonceCipher.dec (params p v) (impl p q v d f) k m x =
      NonceCipher.enc (params p v) (impl p q v d f) k m x := by
  rw [NonceCipher.dec,NonceCipher.enc,Glue.out1_eq_map _ _ rfl,Glue.out1_eq_map _ _ rfl]
  rfl

set_option maxHeartbeats 600000 in
theorem correct (p : Cipher.Params) (q : PRF.Params) (v d : ℕ) (f : Impl PRF.sig)
    (hf : PRF.WellFormed q f) (hk : p.keyLen=q.keyLen) (hi : d+v=q.inLen)
    (hb : ∀ m, Cipher.IsMsg p m → blocks q.outLen m ≤ 2^d)
    (hw : ∀ m, Cipher.IsMsg p m → blocks q.outLen m*q.outLen=m.length) :
    NonceCipher.Correct (params p v) (impl p q v d f) := by
  intro k m x hK hm hx
  have G := detFun_eval q f hf (fun z w => ⟨_,CTRI.eval_eq_outF q f z w⟩) k (hK.trans hk)
  obtain ⟨pad,_,hpad⟩ := padW_det _ G (iv d x) (blocks q.outLen m) 0
  have hc : Cipher.IsMsg p (xorWord m pad) := by
    unfold Cipher.IsMsg HasLen
    rw [length_xorWord]
    exact hm
  rw [NonceCipher.decryptLaw,law _ _ _ _ _ hf hk hi hb hw _ _ _ hK hm hx,decLaw,hpad,PMF.pure_map,PMF.pure_bind]
  rw [same]
  rw [law _ _ _ _ _ hf hk hi hb hw _ _ _ hK hc hx,decLaw,
    show blocks q.outLen (xorWord m pad) = blocks q.outLen m by simp [blocks,length_xorWord],
    hpad,PMF.pure_map,xorWord_xorWord_right,PMF.pure_apply_self]

theorem cost : ∃ K D : ℕ, ∀ (p : Cipher.Params) (q : PRF.Params) (v d : ℕ) (f : Impl PRF.sig),
    NonceCipher.cost (impl p q v d f) ≤ 1000000*budget p v d*
      (K*(CTRPad.publicSize ⟨p,q,2^d⟩+1)^D*(PRF.cost f)^6) := by
  obtain ⟨K,D,h⟩ := CTRPad.impl_cost
  refine ⟨K,D,fun p q v d f => ?_⟩
  let J := CTRPad.impl p q (2^d) f
  have hdec : (J.machine Cipher.Alg.dec).cost ≤ Cipher.cost J := by
    unfold Cipher.cost Machine.cost
    omega
  have hm : (mode p q v d f).cost ≤ 500000*budget p v d*(K*(CTRPad.publicSize ⟨p,q,2^d⟩+1)^D*(PRF.cost f)^6) :=
    (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (NonceCounterWire.cost ..))
      (hdec.trans (h ⟨p,q,2^d⟩ f)))
  change (mode p q v d f).time + (mode p q v d f).time + ((mode p q v d f).descLen + (mode p q v d f).descLen) ≤ _
  calc
    _ = 2*(mode p q v d f).cost := by unfold Machine.cost;omega
    _ ≤ _ := (Nat.mul_le_mul_left 2 hm).trans_eq (by ring)

end Foundations.NonceCounterTape
