import Definitions.Def_Foundations_ThresholdCCAOpenPort

/-! # Ordinary and auxiliary opening bounds, uniform over supported keys -/
namespace Foundations.ThresholdCCAOpenWidth
open SigabaNeo Cslib Turing GenericThresholdDecC
open GenericThresholdSig (Word Key)

theorem canonical_length (b : PKE.Params) (w : Word) : (canonical b w).length≤w.length+1 := by
  cases w with
  | nil => rfl
  | cons tag w =>
    cases tag
    · simp [canonical,PKE.decodeResult,PKE.encResult]
    · by_cases h : PKE.IsMsg b w <;> simp [canonical,PKE.decodeResult,PKE.encResult,h]

theorem ordinary (b : PKE.Params) (E : Impl PKE.sig) (bit : Bool) (pk sk c : Word)
    (log : List Word) (y : Word × List Word) (hy : y∈(PKE.ccaOracle b E false bit pk sk (PKE.decOp,c) log).support) :
    y.1.length≤PKE.cost E+1 := by
  simp only [PKE.ccaOracle,show PKE.decOp≠PKE.encOp by decide,ite_false] at hy
  split at hy
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hy;simp
  · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    have size := ElGamalR.length_out1_le E PKE.Alg.dec (PKE.paramsWord b) [sk,c] w hw
    exact (canonical_length b w).trans (by unfold PKE.cost;omega)

theorem single (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (i : Fin p.n) (key : Key) (hk : key∈(PKE.keyGen b E).support) (c d : Word) (hd : ThresholdDec.IsAD p d) :
    ThresholdDec.dec p (implementation p b S E) (GenericThresholdDec.serverKey i key.2) c d =
      if VectorGuard.check p.n (PKE.cost (base b E)) c then
        (PKE.dec b E key.2 (Adaptive.part p (PKE.cost (base b E)) c i)).map (untag b d) else PMF.pure [] := by
  let ks := List.replicate p.n key
  have len : ks.length=p.n := by simp [ks]
  let t : Fin ks.length := ⟨i.val,by rw [len];exact i.isLt⟩
  have h := arbitrary_ciphertext p b S (base b E) ks len (by intro z hz;have := List.eq_of_mem_replicate hz;simpa only [this,base_gen] using hk) t d c hd
  have un : untag b d = fun x => GenericThresholdDec.untag d (canonical b x) := rfl
  simpa [ks,t,implementation,Adaptive.part,base_dec,PMF.map_comp,Function.comp_def,un] using h

theorem batch (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (ks : List Word) (c d : Word) (xs : List Word) (hx : xs∈(ThresholdCCAOpenPrepare.samples p b S E ks c d).support) :
    (encodeTuple xs).length≤ks.length*(2*((implementation p b S E).machine ThresholdDec.Alg.dec).time+1) := by
  let I := implementation p b S E
  let f := fun sk => ThresholdDec.dec p I sk c d
  have h := GenericThresholdSig.seq_valid f (fun _ w => w.length≤(I.machine ThresholdDec.Alg.dec).time) ks
    (fun sk _ w hw => ElGamalR.length_out1_le I ThresholdDec.Alg.dec (ThresholdDec.paramsWord p) [sk,c,d] w hw) xs hx
  apply GenericThresholdDec.tuple_bound _ _ _ h.1.le
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hw
  have hi' : i<ks.length := by omega
  exact h.2 (ks[i],xs[i]) (List.mem_iff_getElem.mpr ⟨i,by simp [hi,hi'],by simp⟩)

end Foundations.ThresholdCCAOpenWidth
