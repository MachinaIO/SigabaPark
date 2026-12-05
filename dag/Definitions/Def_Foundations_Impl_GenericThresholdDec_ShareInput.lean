import Definitions.Def_Foundations_Impl_GenericThresholdDec_Wires

/-! # Invoke the sharing machine while retaining public keys and associated data -/
namespace Foundations.GenericThresholdDec.ShareInput
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM
open GenericThresholdSig (Word)
def ins : List (Fin 42) := [1,2,3,4]
def core (B : ℕ) (pw : Word) : Prog 42 :=
  putW 6 pw ⨾ frmL 7 B [6,3] ⨾ frmL 41 (4*B+2) [7,2,4]
theorem shape (B : ℕ) (pw : Word) : (core B pw).LoopFree ∧ (core B pw).CoinFree :=
  ⟨⟨loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..)
    (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..))⟩
noncomputable def prep (B : ℕ) (pw : Word) := parseM ins (core B pw) (B+1) (8*B+4)
theorem prep_run (B : ℕ) (pw tw pk m d : Word) (hw : pw.length ≤ B) (ht : tw.length ≤ B)
    (hk : pk.length ≤ B) (hm : m.length ≤ B) (hd : d.length ≤ B) :
    (prep B pw).run (encodeTuple [tw,pk,m,d]) = PMF.pure (encodeTuple [encodeTuple [pw,m],pk,d]) := by
  rw [prep,run_parseM ins (by unfold ins Reserved; decide) _ (shape ..).1 (shape ..).2 _ _ [tw,pk,m,d] rfl
    (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl <;> omega) (by simp [GGM.length_encodeTuple'];omega)]
  simp only [core,run_seq,run_putW]
  rw [run_frmL_full 7 B [6,3] _ (by decide) (by decide) (by intro j hj; simp at hj; rcases hj with rfl|rfl <;> simp [ins,ld,updApp,hw,hm]),
    run_frmL 41 (4*B+2) [7,2,4] _ (by decide) (by decide) (by intro j hj; simp at hj; rcases hj with rfl|rfl|rfl <;>
      simp [ins,ld,updApp,clrL,GGM.length_encodeTuple'] <;> omega)]
  simp [ins,ld,updApp,clrL]

noncomputable def machine (p : ThresholdDec.Params) (S : Impl SecretSharing.sig) (B : ℕ) :=
  (prep B (SecretSharing.paramsWord words (sp p))).andThenLin
    (Carry.onFirst (Wires.decoded (S.machine SecretSharing.Alg.share)) (20*(B+1)))
theorem machine_run (p : ThresholdDec.Params) (S : Impl SecretSharing.sig) (B : ℕ) (pk m d : Word)
    (hw : (SecretSharing.paramsWord words (sp p)).length ≤ B) (ht : (ThresholdDec.paramsWord p).length ≤ B)
    (hk : pk.length ≤ B) (hm : m.length ≤ B) (hd : d.length ≤ B) :
    (machine p S B).run (encodeTuple [ThresholdDec.paramsWord p,pk,m,d]) =
    (SecretSharing.share (Z:=words) (sp p) S m).map (fun w => encodeTuple [w,pk,d]) := by
  let u := encodeTuple [SecretSharing.paramsWord words (sp p),m]
  let D := Wires.decoded (S.machine SecretSharing.Alg.share)
  have he : D.run u = SecretSharing.share (Z:=words) (sp p) S m := by
    rw [show D.run u = _ from Wires.decoded_run _ _]; unfold SecretSharing.share out1 Impl.run; rw [PMF.map_comp]; rfl
  rw [machine,Machine.run_andThenLin,prep_run _ _ _ _ _ _ hw ht hk hm hd,PMF.pure_bind]
  change (Carry.onFirst D _).run (frame u ++ encodeTuple [pk,d]) = _
  rw [Carry.run_onFirst _ _ _ _ (by simp [u,GGM.length_encodeTuple'];omega),he]
  rfl

theorem prep_cost (B : ℕ) (pw : Word) : (prep B pw).cost ≤ KM*(200*(B+1)+pw.length)^2 := by
  apply (cost_parseM_le _ (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [ins,core,pcount,pcount_putW,pcount_frmL]; omega

end Foundations.GenericThresholdDec.ShareInput
