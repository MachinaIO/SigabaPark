import Definitions.Def_Foundations_NonceStrideWire
import Definitions.Def_Foundations_NonceStridePad

namespace Foundations.NonceStrideCipher
open SigabaNeo Cslib CTR NonceStrideWire NonceStrideMultiply OTP
open NonceCounterWire (params)

noncomputable def mode (p : Cipher.Params) (q : PRF.Params) (v L : ℕ) (f : Impl PRF.sig) :=
  (prep p v q.inLen L).andThenLin ((CTRPad.impl p q L f).machine Cipher.Alg.dec)
noncomputable def impl (p : Cipher.Params) (q : PRF.Params) (v L : ℕ) (f : Impl PRF.sig) : Impl NonceCipher.sig where
  machine _ := mode p q v L f
  deterministic _ _ := Carry.deterministic_andThenLin _ _ (NonceStrideWire.det p v q.inLen L) ((CTRPad.impl p q L f).deterministic _ rfl)

theorem law (p : Cipher.Params) (q : PRF.Params) (v L : ℕ) (f : Impl PRF.sig)
    (hf : PRF.WellFormed q f) (hk : p.keyLen=q.keyLen) (hn : 2^v*L ≤ 2^q.inLen)
    (k m x : List Bool) (hK : k.length=p.keyLen) (hm : Cipher.IsMsg p m) (hx : x.length=v) :
    NonceCipher.enc (params p v) (impl p q v L f) k m x =
      (padW q.inLen (PRF.eval q f k) (base q.inLen L x) 0 (CTRPad.rounds q L)).map (xorWord m) := by
  rw [← NonceStridePad.dec_full p q L f hf k (base q.inLen L x) m (hK.trans hk)
    (SigabaNeo.Lattices.Algo.length_toBits ..) hm]
  rw [NonceCipher.enc,Cipher.dec,Glue.out1_eq_map _ _ rfl,Glue.out1_eq_map _ _ rfl]
  change PMF.map _ (((prep p v q.inLen L).andThenLin _).run _) = _
  rw [Machine.run_andThenLin,NonceStrideWire.run _ _ _ _ _ _ _ hK hm hx hn,PMF.pure_bind]

theorem same (p : Cipher.Params) (q : PRF.Params) (v L : ℕ) (f : Impl PRF.sig) (k m x : List Bool) :
    NonceCipher.dec (params p v) (impl p q v L f) k m x =
      NonceCipher.enc (params p v) (impl p q v L f) k m x := by
  rw [NonceCipher.dec,NonceCipher.enc,Glue.out1_eq_map _ _ rfl,Glue.out1_eq_map _ _ rfl]
  rfl

set_option maxHeartbeats 600000 in
theorem correct (p : Cipher.Params) (q : PRF.Params) (v L : ℕ) (f : Impl PRF.sig)
    (hf : PRF.WellFormed q f) (hk : p.keyLen=q.keyLen) (hn : 2^v*L ≤ 2^q.inLen) :
    NonceCipher.Correct (params p v) (impl p q v L f) := by
  intro k m x hK hm hx
  have G := detFun_eval q f hf (fun z w => ⟨_,CTRI.eval_eq_outF q f z w⟩) k (hK.trans hk)
  obtain ⟨pad,_,hpad⟩ := padW_det _ G (base q.inLen L x) (CTRPad.rounds q L) 0
  have hc : Cipher.IsMsg p (xorWord m pad) := by
    unfold Cipher.IsMsg HasLen
    rw [length_xorWord]
    exact hm
  rw [NonceCipher.decryptLaw,law _ _ _ _ _ hf hk hn _ _ _ hK hm hx,hpad,PMF.pure_map,PMF.pure_bind]
  rw [same]
  rw [law _ _ _ _ _ hf hk hn _ _ _ hK hc hx,hpad,PMF.pure_map,xorWord_xorWord_right,PMF.pure_apply_self]

theorem cost : ∃ K D : ℕ, ∀ (p : Cipher.Params) (q : PRF.Params) (v L : ℕ) (f : Impl PRF.sig),
    NonceCipher.cost (impl p q v L f) ≤ 1000000*budget p v q.inLen L*
      (K*(CTRPad.publicSize ⟨p,q,L⟩+1)^D*(PRF.cost f)^6) := by
  obtain ⟨K,D,h⟩ := CTRPad.impl_cost
  refine ⟨K,D,fun p q v L f => ?_⟩
  let J := CTRPad.impl p q L f
  have hdec : (J.machine Cipher.Alg.dec).cost ≤ Cipher.cost J := by
    unfold Cipher.cost Machine.cost
    omega
  have hm : (mode p q v L f).cost ≤ 500000*budget p v q.inLen L*(K*(CTRPad.publicSize ⟨p,q,L⟩+1)^D*(PRF.cost f)^6) :=
    (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (NonceStrideWire.cost ..))
      (hdec.trans (h ⟨p,q,L⟩ f)))
  change (mode p q v L f).time + (mode p q v L f).time + ((mode p q v L f).descLen + (mode p q v L f).descLen) ≤ _
  calc
    _ = 2*(mode p q v L f).cost := by unfold Machine.cost;omega
    _ ≤ _ := (Nat.mul_le_mul_left 2 hm).trans_eq (by ring)

end Foundations.NonceStrideCipher
