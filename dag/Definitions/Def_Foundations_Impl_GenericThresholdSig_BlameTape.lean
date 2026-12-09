import Definitions.Def_Foundations_Impl_GenericThresholdDec_KeyGen
import Definitions.Def_Foundations_Impl_GenericThresholdSig_MapLoop

/-! # Checking a labeled signature share by calling the ordinary verifier -/
namespace Foundations.GenericThresholdSig.BlameTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP

def accepted := encodeTuple [[true]]

theorem accept_iff (raw : Word) : (decodeTuple 1 raw).getD 0 [] = [true] ↔ raw = accepted := by
  constructor
  · intro h
    unfold decodeTuple at h
    split at h
    · next henc =>
      obtain ⟨hl,he⟩ := Classical.choose_spec henc
      obtain ⟨y,hy⟩ := List.length_eq_one_iff.mp hl
      rw [hy] at h he
      change y = [true] at h
      simpa [accepted,h] using he.symm
    · simp at h
  · rintro rfl
    have h := decodeTuple_encodeTuple [[true]]
    change decodeTuple 1 accepted = [[true]] at h
    simp [h]

def resultP (T : ℕ) : Prog 42 := rdN 4 0 39 (T+1) ⨾ putW 5 accepted ⨾
  .prim (.eq 4 5 6) ⨾ .ifBit 6 (Prog.nop 41) (.prim (.copy 41 0))

theorem result_shape (T : ℕ) : (resultP T).LoopFree ∧ (resultP T).CoinFree := by
  have h := cf_rdN (4 : Fin 42) 0 39 (T+1)
  have g := coinFree_putW (5 : Fin 42) accepted
  exact ⟨⟨lf_rdN ..,loopFree_putW ..,trivial,trivial,trivial⟩,
    SchnorrM.SchnorrImpl.cf_seq h (SchnorrM.SchnorrImpl.cf_seq g rfl)⟩

noncomputable def resultM (T L : ℕ) := boundedM (resultP T) (2*T+1+L)

theorem result_run (T L : ℕ) (raw tag : Word) (hr : raw.length ≤ T) (ht : tag.length ≤ L) :
    (resultM T L).run (MultiTapeTM.frame raw ++ tag) = PMF.pure (if raw = accepted then [] else tag) := by
  rw [resultM,run_boundedM _ (result_shape ..).1 (result_shape ..).2,List.take_of_length_le (by simp; omega)]
  rw [resultP,run_seq,run_rdN (by decide) (by decide) (by decide) raw tag _ _
      (by simp [inputStore]) (by simp [inputStore]) (by omega),run_seq,run_putW,run_seq,run_prim,run_ifBit]
  by_cases h : raw = accepted <;> simp [Prim.apply,inputStore,Function.update_apply,hd,h,run_nop,run_prim]

noncomputable def checkM (S : Impl Signature.sig) (L : ℕ) :=
  let V := S.machine Signature.Alg.verify
  (Carry.onFirst V L).andThenLin (resultM V.time L)

def job (b : Signature.Params) (pk m w tag : Word) :=
  MultiTapeTM.frame (encodeTuple [Signature.paramsWord b,pk,m,w]) ++ tag

open Classical in
theorem check_run (b : Signature.Params) (S : Impl Signature.sig) (pk m w tag : Word) (L : ℕ)
    (hl : (job b pk m w tag).length ≤ L) :
    (checkM S L).run (job b pk m w tag) = PMF.pure (if ok b S pk m w then [] else tag) := by
  let V := S.machine Signature.Alg.verify
  let x := encodeTuple [Signature.paramsWord b,pk,m,w]
  obtain ⟨raw,he⟩ := run_pure_of_det V (S.deterministic _ (by decide)) x
  have ht := MLoop.length_le_time_of_mem_run V x raw (by simp [he])
  have htag : tag.length ≤ L := by simp [job] at hl; omega
  have hv : Signature.verify b S pk m w = PMF.pure ((decodeTuple 1 raw).getD 0 []) := by
    unfold Signature.verify out1 Impl.run
    change (((V.run x).map (decodeTuple 1)).map _) = _
    simp [he,PMF.pure_map]
  have hok : ok b S pk m w ↔ raw = accepted := by simpa [ok,hv] using (accept_iff raw)
  change (((Carry.onFirst V L).andThenLin _).run (MultiTapeTM.frame x ++ tag)) = _
  rw [Machine.run_andThenLin,Carry.run_onFirst _ _ _ _ hl,he,PMF.pure_map,PMF.pure_bind,
    result_run _ _ _ _ ht htag]
  simp [hok]

theorem det_check (S : Impl Signature.sig) (L : ℕ) : (checkM S L).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst _ (S.deterministic _ (by decide)) _)
    (deterministic_boundedM _ (result_shape ..).2 _)

theorem result_cost (T L : ℕ) : (resultM T L).cost ≤ (KM + 6*3^42*65*241)*(L+40*(T+1))^2 := by
  apply (cost_boundedM_le _ (result_shape ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [resultP,pcount,pcount_rdN,pcount_putW,accepted,GGM.length_encodeTuple',Prog.nop]
  omega

end Foundations.GenericThresholdSig.BlameTape
