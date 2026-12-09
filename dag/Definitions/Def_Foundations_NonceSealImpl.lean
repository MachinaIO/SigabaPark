import Definitions.Def_Foundations_NonceOpenDecrypt

namespace Foundations.NonceSealImpl
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP NonceSealTape
def params (s : ℕ) (E : NonceCipher.Params) (M : NonceMAC.Params) (ad : Finset ℕ) : AEAD.Params :=
  ⟨s,E.keyLen+M.keyLen,E.msgLens,ad,E.nonceLen⟩

def packetCap (p : AEAD.Params) (ct tt : ℕ) :=
  2*((AEAD.paramsWord p).length + p.keyLen + (2*ct+2*tt+2) + p.adLens.sup id + p.nonceLen)+5

def limit (p : AEAD.Params) (E : NonceCipher.Params) (M : NonceMAC.Params) (I : Impl NonceCipher.sig) (J : Impl NonceMAC.sig) :=
  1 + packetCap p (I.machine NonceCipher.Alg.enc).time (J.machine NonceMAC.Alg.sign).time +
  (NonceCipher.paramsWord E).length + (NonceMAC.paramsWord M).length +
  p.msgLens.sup id + NonceCipher.cost I + NonceMAC.cost J + E.keyLen + M.keyLen

theorem det_parse (ins : List (Fin 42)) (P : Prog 42) (hc : P.CoinFree) (B n : ℕ) :
    (parseM ins P B n).Deterministic := by
  apply Kit.deterministic_machineC
  change (parseP ins P B).CoinFree
  exact Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,hc⟩

theorem det_decode (A : Machine) (h : A.Deterministic) : (GenericThresholdDec.Wires.decoded A).Deterministic :=
  Carry.deterministic_andThenLin _ _ h (deterministic_boundedM _ (ElGamalM.cf_dec1P ..) _)

theorem det_enc (N : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) : (NonceSealEncrypt.machine N E I M J).Deterministic :=
  Carry.deterministic_carry _ _ _ _ (det_parse _ _ (first_cf ..) _ _)
    (det_decode _ (I.deterministic NonceCipher.Alg.enc rfl))
    (Carry.deterministic_carry _ _ _ _ (det_parse _ _ (second_cf ..) _ _)
      (det_decode _ (J.deterministic NonceMAC.Alg.sign rfl)) (det_parse _ _ (last_cf ..) _ _))

theorem det_dec (B N : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) : (NonceOpenDecrypt.machine B N E I M J).Deterministic := by
  apply Carry.deterministic_andThenLin
  · apply deterministic_boundedM
    exact (HashAuthTape.guarded_shape _ (NonceOpenNormalize.shapes B).1 (NonceOpenNormalize.shapes B).2 _ _).2
  · apply Carry.deterministic_andThenLin _ _ (det_parse _ _ (NonceOpenAdmission.shape ..).2 _ _)
    exact Carry.deterministic_carry _ _ _ _ (det_parse _ _ (NonceOpenTape.prepare_cf ..) _ _)
      (det_decode _ (I.deterministic NonceCipher.Alg.dec rfl))
      (Carry.deterministic_carry _ _ _ _ (det_parse _ _ (NonceOpenTape.swap_cf ..) _ _)
        (det_decode _ (J.deterministic NonceMAC.Alg.verify rfl)) (det_parse _ _ (NonceOpenVerdict.shape ..).2 _ _))

noncomputable def impl (p : AEAD.Params) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) : Impl AEAD.sig where
  machine a := if a = AEAD.Alg.enc then NonceSealEncrypt.machine (limit p E M I J) E I M J else
    NonceOpenDecrypt.machine (packetCap p (I.machine NonceCipher.Alg.enc).time (J.machine NonceMAC.Alg.sign).time)
      (limit p E M I J) E I M J
  deterministic a _ := by
    split
    · exact det_enc _ E I M J
    · exact det_dec _ _ E I M J

@[simp] theorem machine_dec (p : AEAD.Params) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) :
    (impl p E I M J).machine AEAD.Alg.dec = NonceOpenDecrypt.machine
      (packetCap p (I.machine NonceCipher.Alg.enc).time (J.machine NonceMAC.Alg.sign).time) (limit p E M I J) E I M J := by
  simp only [impl,if_neg (by decide : AEAD.Alg.dec ≠ AEAD.Alg.enc)]

@[simp] theorem machine_enc (p : AEAD.Params) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) :
    (impl p E I M J).machine AEAD.Alg.enc = NonceSealEncrypt.machine (limit p E M I J) E I M J := rfl

theorem enc (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (M : NonceMAC.Params) (J : Impl NonceMAC.sig)
    (ad : Finset ℕ) (ke km m d iv : W) (he : ke.length=E.keyLen) (hk : km.length=M.keyLen)
    (hm : NonceCipher.IsMsg E m) (hd : d.length ∈ ad) (hi : iv.length=E.nonceLen) :
    let p := params s E M ad
    AEAD.enc p (impl p E I M J) (ke++km) m d iv = AssociatedEtMHost.encrypt E I M J ke km m d iv := by
  let p := params s E M ad
  have h₁ := Finset.le_sup (f := id) hm
  have h₂ := Finset.le_sup (f := id) hd
  change m.length ≤ E.msgLens.sup id at h₁
  change d.length ≤ ad.sup id at h₂
  change AEAD.enc p _ _ _ _ _ = _
  unfold AEAD.enc out1 Impl.run
  change (((NonceSealEncrypt.machine (limit p E M I J) E I M J).run
    (encodeTuple [AEAD.paramsWord p,ke++km,m,d,iv])).map (decodeTuple 1)).map _ = _
  rw [NonceSealEncrypt.law _ E I M J _ _ _ _ _ _ he]
  · simp only [PMF.map_comp,Function.comp_def]
    convert PMF.map_id (AssociatedEtMHost.encrypt E I M J ke km m d iv) using 1
    congr 1
    funext w; change (decodeTuple 1 (encodeTuple [w])).getD 0 [] = w
    rw [show decodeTuple 1 (encodeTuple [w]) = [w] from decodeTuple_encodeTuple [w]]; rfl
  all_goals simp only [limit,packetCap,p,params,NonceCipher.cost,NonceMAC.cost] <;> omega

end Foundations.NonceSealImpl
