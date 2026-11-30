import Definitions.Def_Foundations_NonceOpenAdmission
import Definitions.Def_Foundations_NonceOpenTape
import Definitions.Def_Foundations_NonceOpenNormalize
import Definitions.Def_Foundations_NonceOpenVerdict

namespace Foundations.NonceOpenDecrypt
open SigabaNeo NonceSealTape GenericThresholdDec.Wires

noncomputable def final (N : ℕ) (J : Impl NonceMAC.sig) :=
  Carry.carry (NonceOpenTape.swapM (width N)) (decoded (J.machine NonceMAC.Alg.verify))
    (NonceOpenVerdict.machine (width N)) (width (width N))
noncomputable def body (N : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) :=
  Carry.carry (NonceOpenTape.prepareM N E.keyLen (NonceCipher.paramsWord E) (NonceMAC.paramsWord M))
    (decoded (I.machine NonceCipher.Alg.dec)) (final N J) (width N)
noncomputable def machine (B N : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) :=
  (NonceOpenNormalize.machine B E.keyLen).andThenLin ((NonceOpenAdmission.machine N M.msgLens).andThenLin (body N E I M J))

noncomputable def decision (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ke km c t d iv f : W) :=
  (NonceMAC.verify M J km (encodeTuple [c,d]) t iv).bind fun v =>
    if v = [true] ∧ f = [true] then
      (NonceCipher.dec E I ke c iv).map (fun m => encodeTuple [[true],m])
    else PMF.pure NonceOpenVerdict.reject

theorem body_run (N : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params) (J : Impl NonceMAC.sig)
    (ap ke km c t d iv f : W) (he : ke.length=E.keyLen) (hap : ap.length ≤ N) (hke : ke.length ≤ N)
    (hkm : km.length ≤ N) (hc : c.length ≤ N) (ht : t.length ≤ N) (hd : d.length ≤ N)
    (hi : iv.length ≤ N) (hf : f.length ≤ N) (hE : (NonceCipher.paramsWord E).length ≤ N)
    (hM : (NonceMAC.paramsWord M).length ≤ N) (hdec : (I.machine NonceCipher.Alg.dec).time ≤ N)
    (hver : (J.machine NonceMAC.Alg.verify).time ≤ N) :
    (body N E I M J).run (encodeTuple [ke++km,ap,c,t,d,iv,f]) = decision E I M J ke km c t d iv f := by
  let arg := encodeTuple [NonceMAC.paramsWord M,km,encodeTuple [c,d],t,iv]
  have hw : arg.length ≤ width N := by simp [arg,width,GGM.length_encodeTuple']; omega
  have hN : N ≤ width N := by simp [width]; omega
  have heval : (decoded (I.machine NonceCipher.Alg.dec)).run (encodeTuple [NonceCipher.paramsWord E,ke,c,iv]) =
      NonceCipher.dec E I ke c iv := by
    rw [decoded_run]; unfold NonceCipher.dec out1 Impl.run; rw [PMF.map_comp]; rfl
  have hval : (decoded (J.machine NonceMAC.Alg.verify)).run arg = NonceMAC.verify M J km (encodeTuple [c,d]) t iv := by
    rw [decoded_run]; unfold NonceMAC.verify out1 Impl.run; rw [PMF.map_comp]; rfl
  rw [body,Carry.run_carry_tuple _ _ _ _ _ _ _
    (NonceOpenTape.prepare_law N _ _ _ ke km ap c t d iv f he hke hkm hap hc ht hd hi hf hE hM)
    (by simp [width,GGM.length_encodeTuple']; omega),heval]
  let V := NonceMAC.verify M J km (encodeTuple [c,d]) t iv
  let D := NonceCipher.dec E I ke c iv
  have hh : (decision E I M J ke km c t d iv f) =
      D.bind (fun m => V.bind (fun v => PMF.pure (if v = [true] ∧ f = [true] then encodeTuple [[true],m] else NonceOpenVerdict.reject))) := by
    rw [PMF.bind_comm]
    unfold decision
    congr 1; funext v
    split <;> simp [*,PMF.bind_pure_comp,D,V,Function.comp_def]
    exact (PMF.bind_pure_comp ..).symm
  rw [hh]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro m hm
  have hm' := (ElGamalR.length_out1_le I NonceCipher.Alg.dec _ _ m hm).trans hdec
  rw [final,Carry.run_carry_tuple _ _ _ _ _ _ _ (NonceOpenTape.swap_law (width N) m arg f (hm'.trans hN) hw (hf.trans hN))
    (by simp [GGM.length_encodeTuple',width] at hw ⊢; omega),hval]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro v hv
  exact NonceOpenVerdict.law _ _ _ _ (((ElGamalR.length_out1_le J NonceMAC.Alg.verify _ _ v hv).trans hver).trans hN)
    (hm'.trans hN) (hf.trans hN)

theorem rejected (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params) (J : Impl NonceMAC.sig)
    (ke km c t d iv f : W) (hf : f ≠ [true]) :
    decision E I M J ke km c t d iv f = PMF.pure NonceOpenVerdict.reject := by simp [decision,hf]

theorem law (B N : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params) (J : Impl NonceMAC.sig)
    (ap ke km w d iv : W) (he : ke.length = E.keyLen) (hke : E.keyLen ≤ N) (hB : B ≤ N) (h1 : 1 ≤ N)
    (hE : (NonceCipher.paramsWord E).length ≤ N) (hM : (NonceMAC.paramsWord M).length ≤ N)
    (hdec : (I.machine NonceCipher.Alg.dec).time ≤ N) (hver : (J.machine NonceMAC.Alg.verify).time ≤ N) :
    (machine B N E I M J).run (encodeTuple [ap,ke++km,w,d,iv]) =
      if (encodeTuple [ap,ke++km,w,d,iv]).length ≤ B then
        decision E I M J ke km (NonceOpenNormalize.left w) (NonceOpenNormalize.right w) d iv (NonceOpenAdmission.flag M.msgLens (NonceOpenNormalize.left w) d (NonceOpenNormalize.tag w))
      else PMF.pure NonceOpenVerdict.reject := by
  rw [machine,Machine.run_andThenLin,NonceOpenNormalize.law]
  split
  next h =>
    rw [PMF.pure_bind]
    simp [GGM.length_encodeTuple'] at h
    have hl := NonceOpenNormalize.bounded_left w
    have hr := NonceOpenNormalize.bounded_right w
    have hf : (NonceOpenNormalize.tag w).length ≤ N := by simpa [NonceOpenNormalize.tag] using h1
    rw [Machine.run_andThenLin,NonceOpenNormalize.fields,NonceOpenAdmission.law N M.msgLens _ _ _ _ _ _ _
      (by simp; omega) (by omega) (by omega) (by omega) (by omega) (by omega) hf,PMF.pure_bind]
    exact body_run N E I M J ap ke km _ _ d iv _ he (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by unfold NonceOpenAdmission.flag; split <;> simp_all) hE hM hdec hver
  next =>
    rw [PMF.pure_bind,Machine.run_andThenLin,NonceOpenNormalize.fallback]
    have he' : (unary E.keyLen).length = E.keyLen := List.length_replicate
    rw [NonceOpenAdmission.law _ _ _ _ _ _ _ _ _ (he'.le.trans hke) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simpa using h1),PMF.pure_bind]
    have hf : NonceOpenAdmission.flag M.msgLens [] [] [false] = [false] := by simp [NonceOpenAdmission.flag]
    rw [hf]
    simpa [rejected] using body_run N E I M J [] (unary E.keyLen) [] [] [] [] [] [false] he' (by simp)
      (by rw [he']; exact hke) (by simp) (by simp) (by simp) (by simp) (by simp) (by simpa using h1) hE hM hdec hver

end Foundations.NonceOpenDecrypt
