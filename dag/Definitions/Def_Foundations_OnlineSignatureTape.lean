import Definitions.Def_Foundations_CertifiedStream
import Definitions.Def_Foundations_RevocationTreeCipherCall

/-! # A costed online signing machine for a certified one-time key

Boneh–Shoup §14.5.1. The online input is the ephemeral secret key, message,
ephemeral public key and offline certificate. The machine invokes the
one-time signer once, carries the public key and certificate, and emits the
three signature fields. Every tape parser has a bounded clock. -/
namespace Foundations.OnlineSignatureTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM GlueP Cslib Turing ElGamalM
open CertifiedStream (W)

def build (pw : W) (B : ℕ) : Prog 42 :=
  putW 5 pw ⨾ frmL 6 B [5,1,2] ⨾ frmL 41 (8*B+8) [6,3,4]
def finishP (B : ℕ) : Prog 42 := frmL 41 B [2,3,1]
theorem shape (pw : W) (B : ℕ) : (build pw B).LoopFree ∧ (build pw B).CoinFree :=
  ⟨⟨loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..)
    (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..))⟩

noncomputable def machine (p : Signature.Params) (one : Impl Signature.sig) (B : ℕ) :=
  let n := 24*(B+1)
  (parseM [1,2,3,4] (build (Signature.paramsWord p) B) B n).andThenLin
    ((Carry.onFirst (RevocationTree.Call.single (one.machine Signature.Alg.sign)) n).andThenLin
      (parseM [1,2,3] (finishP B) B n))

theorem prepare (pw sk m pk cert : W) (B : ℕ) (hp : pw.length<B) (hs : sk.length<B)
    (hm : m.length<B) (hk : pk.length<B) (hc : cert.length<B) :
    (parseM [1,2,3,4] (build pw B) B (24*(B+1))).run (encodeTuple [sk,m,pk,cert]) =
      PMF.pure (encodeTuple [encodeTuple [pw,sk,m],pk,cert]) := by
  rw [run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by simp [hs,hm,hk,hc]) (by simp [GGM.length_encodeTuple'];omega)]
  simp only [build,run_seq,run_putW]
  rw [run_frmL_full 6 B [5,1,2] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;> simp [ld,updApp] <;> omega)]
  rw [run_frmL_full 41 (8*B+8) [6,3,4] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;> simp [ld,updApp,clrL,GGM.length_encodeTuple'] <;> omega)]
  simp [ld,updApp,clrL]

theorem emit (v pk cert : W) (B : ℕ) (hv : v.length<B) (hk : pk.length<B) (hc : cert.length<B) :
    (parseM [1,2,3] (finishP B) B (24*(B+1))).run (encodeTuple [v,pk,cert]) =
      PMF.pure (encodeTuple [pk,cert,v]) := by
  unfold finishP
  rw [run_parseM _ (by unfold Reserved;decide) _ (lf_frmL ..) (cf_frmL ..) _ _ _ rfl
    (by simp [hv,hk,hc]) (by simp [GGM.length_encodeTuple'];omega)]
  rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;> simp [ld,updApp] <;> omega)]
  simp [ld,updApp,clrL]

theorem law (p : Signature.Params) (one : Impl Signature.sig) (sk m pk cert : W) (B : ℕ)
    (hp : (Signature.paramsWord p).length<B) (hs : sk.length<B) (hm : m.length<B)
    (hk : pk.length<B) (hc : cert.length<B) (ht : (one.machine Signature.Alg.sign).time < B) :
    (machine p one B).run (encodeTuple [sk,m,pk,cert]) =
      (CertifiedStream.online p one ((pk,sk),cert) m).map (fun o => encodeTuple [o.1,o.2.1,o.2.2]) := by
  let M := one.machine Signature.Alg.sign
  let u := encodeTuple [Signature.paramsWord p,sk,m]
  have hlen : (encodeTuple [u,pk,cert]).length≤24*(B+1) := by
    simp [u,GGM.length_encodeTuple']; omega
  rw [machine,Machine.run_andThenLin,prepare _ _ _ _ _ B hp hs hm hk hc,PMF.pure_bind,
    Machine.run_andThenLin,Prog.encodeTuple_cons,Carry.run_onFirst _ _ u (encodeTuple [pk,cert]) (by simpa only [Prog.encodeTuple_cons] using hlen),
    RevocationTree.Call.single_run,PMF.bind_map,PMF.bind_map]
  simp only [CertifiedStream.online,Signature.sign,Glue.out1_eq_map one Signature.Alg.sign (by decide),PMF.map_comp]
  rw [← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro raw hr
  have hv := (EtM.length_decode_le raw).trans (MLoop.length_le_time_of_mem_run M u raw hr)
  exact emit (StreamCipher.dec1 raw) pk cert B (hv.trans_lt ht) hk hc

theorem cost (p : Signature.Params) (one : Impl Signature.sig) (B : ℕ) (hp : (Signature.paramsWord p).length≤B) :
    let M := one.machine Signature.Alg.sign
    (machine p one B).cost ≤ 500000*(KM*(500*(B+1))^2)*
      (500000*(Carry.onFirstFactor (24*(B+1))*RevocationTree.Call.singleCost M.cost)*(KM*(500*(B+1))^2)) := by
  let n := 24*(B+1)
  have h₁ := cost_parseM_le [1,2,3,4] (shape (Signature.paramsWord p) B).1 B n
  have h₂ := cost_parseM_le [1,2,3] (lf_frmL 41 B [2,3,1]) B n
  have h₁' := h₁.trans (Nat.mul_le_mul_left KM (Nat.pow_le_pow_left (m := 500*(B+1)) (by
    simp [build,pcount,pcount_putW,pcount_frmL,n];omega) 2))
  have h₂' := h₂.trans (Nat.mul_le_mul_left KM (Nat.pow_le_pow_left (m := 500*(B+1)) (by
    simp [pcount_frmL,n];omega) 2))
  unfold machine
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁')
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul _ h₂'
  exact Nat.mul_le_mul_left _ ((Carry.cost_onFirst_le ..).trans
    (Nat.mul_le_mul_left _ (RevocationTree.Call.single_cost _)))

end Foundations.OnlineSignatureTape
