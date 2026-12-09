import Definitions.Def_Foundations_Impl_GenericThresholdDecC_ServerGuard

/-! # Threshold decryption with a public canonical-vector guard

Server inputs contain an arbitrary ciphertext word. The server accepts exactly
n canonical frames of at most PKE.cost E bits each. Rejected inputs disclose
no secret-dependent decryption result. The clock also checks the outer packet
length; generated keys and allowed AD always fit when the vector is valid.
-/
namespace Foundations.GenericThresholdDecC
open SigabaNeo
open GenericThresholdSig (Word Key)
set_option maxRecDepth 8192
open GenericThresholdDec (serverKey)
noncomputable def guarded (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig) :
    Impl ThresholdDec.sig where
  machine i := if i=ThresholdDec.Alg.dec then ServerGuard.server
    (GenericThresholdDec.Bounds.cap (GenericThresholdDec.Bounds.size p b S E)) p.n (PKE.cost E)
    (GenericThresholdDec.server p b S E) else (GenericThresholdDec.implementation p b S E).machine i
  deterministic := by
    intro i hi
    split_ifs
    · exact ServerGuard.deterministic _ _ _ _ (GenericThresholdDec.MachineBounds.det_server _ _ _ _)
    · exact (GenericThresholdDec.implementation p b S E).deterministic i hi

private theorem packet_bound (a sk c d : Word) (z : ℕ) (ha : a.length ≤ z) (hs : sk.length ≤ 4*z+2)
    (hc : c.length ≤ z*(2*z+1)) (hd : d.length ≤ z) : (encodeTuple [a,sk,c,d]).length ≤ GenericThresholdDec.Bounds.cap z := by
  simp [GGM.length_encodeTuple',GenericThresholdDec.Bounds.cap]; nlinarith [Nat.zero_le (z*z)]

theorem arbitrary_ciphertext (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (ks : List Key) (hn : ks.length=p.n) (hk : ∀ k ∈ ks, k ∈ (PKE.keyGen b E).support)
    (i : Fin ks.length) (d c : Word) (hd : ThresholdDec.IsAD p d) :
    ThresholdDec.dec p (guarded p b S E) (serverKey i ks[i].2) c d =
      if VectorGuard.check p.n (PKE.cost E) c then
        (PKE.dec b E ks[i].2 ((GenericThresholdSig.ShareTape.parts (PKE.cost E) p.n c).getD i [])).map
          (GenericThresholdDec.untag d)
      else PMF.pure [] := by
  let z := GenericThresholdDec.Bounds.size p b S E
  let B := GenericThresholdDec.Bounds.cap z
  let x := encodeTuple [ThresholdDec.paramsWord p,serverKey i ks[i].2,c,d]
  unfold ThresholdDec.dec out1 Impl.run
  change (((ServerGuard.server B p.n (PKE.cost E) _).run x).map (decodeTuple 1)).map _ = _
  rw [ServerGuard.run_server]
  by_cases hc : VectorGuard.check p.n (PKE.cost E) c = true
  · obtain ⟨cs,hl,hw,he⟩ := (VectorGuard.accepts ..).1 hc
    have hnz : p.n ≤ z := by dsimp [z,GenericThresholdDec.Bounds.size];omega
    have hp : (ThresholdDec.paramsWord p).length ≤ z := by dsimp [z,GenericThresholdDec.Bounds.size];omega
    have hb : (PKE.paramsWord b).length ≤ z := by dsimp [z,GenericThresholdDec.Bounds.size];omega
    have hz : z ≤ B := by dsimp [B,GenericThresholdDec.Bounds.cap];nlinarith [Nat.zero_le (z*z)]
    have hez : PKE.cost E ≤ z := by dsimp [z,GenericThresholdDec.Bounds.size];omega
    have hs := (GenericThresholdDec.Bounds.keys_le b E (hk ks[i.val] (List.getElem_mem ..))).2.trans hez
    have ha := (GenericThresholdDec.Bounds.ad_le hd).trans hp
    have huv : i.val+1 ≤ z := by omega
    have hu : (serverKey i ks[i].2).length ≤ 4*z+2 := by simp [serverKey,GGM.length_encodeTuple',unary];omega
    have cv := GenericThresholdDec.tuple_bound cs z z (hl ▸ hnz) (fun v hv => (hw v hv).trans hez)
    have bound := packet_bound _ _ _ _ z hp hu cv ha
    have hh : x.length ≤ B := by simpa only [x,← he] using bound
    rw [if_pos ⟨hh,hc⟩,if_pos hc]
    let j : Fin cs.length := ⟨i.val,by omega⟩
    have hr := GenericThresholdDec.Server.machine_run B p.n b E (ThresholdDec.paramsWord p) ks[i].2 d cs j hl.le
      (huv.trans hz) (hb.trans hz) (hs.trans hz) (ha.trans hz) (fun v hv => ((hw v hv).trans hez).trans hz) bound
    change (((GenericThresholdDec.Server.machine B p.n b E).run _).map _).map _ = _
    rw [← he,hr,← hl,GenericThresholdSig.ShareTape.parts_valid _ _ hw,PMF.map_comp,PMF.map_comp]
    rw [List.getD_eq_getElem _ _ (by omega : i.val < cs.length)]
    congr 1;funext raw
    change (decodeTuple 1 (encodeTuple [GenericThresholdDec.untag d raw])).getD 0 [] = _
    rw [show 1 = [GenericThresholdDec.untag d raw].length from rfl,decodeTuple_encodeTuple]
    rfl
  · rw [if_neg (fun h => hc h.2),if_neg hc,PMF.pure_map,PMF.pure_map]
    rw [show 1 = ([[]] : List Word).length from rfl,decodeTuple_encodeTuple];rfl
end Foundations.GenericThresholdDecC
