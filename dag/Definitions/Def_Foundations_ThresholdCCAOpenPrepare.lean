import Definitions.Def_Foundations_ThresholdCCAOpenRequest
import Definitions.Def_Foundations_ThresholdDecOpenBatch

/-! # Preparing one ordinary opening with auxiliary decryption shares -/
namespace Foundations.ThresholdCCAOpenPrepare
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing GGMHM GenericThresholdDec GenericThresholdDecC
open GenericThresholdSig (Word)

noncomputable def samples (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (ks : List Word) (c d : Word) :=
  Threshold.seqPMF (ks.map (fun sk => ThresholdDec.dec p (GenericThresholdDecC.implementation p b S E) sk c d))

noncomputable def machine (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (B : ℕ) (j : Fin p.n) (ks : List Word) :=
  ((ThresholdCCAOpenRequest.machine B p.n j).andThenLin (ThresholdCCAResume.carry
    (ThresholdDecOpenBatch.batch p b S E B ks (idM B)) B)).andThenLin (ThresholdCCAPackets.machine B .openCommit)

theorem law (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (B : ℕ) (j : Fin p.n) (ks : List Word) (st c d : Word)
    (valid : VectorGuard.check p.n (PKE.cost (base b E)) c=true)
    (hs : st.length≤B) (hq : (encodeTuple [c,d]).length≤B)
    (hp : ∀ f∈ThresholdSigningJobs.prefixes (ThresholdDec.paramsWord p) ks,f.length≤B)
    (hv : ∀ xs∈(samples p b S E ks c d).support,(encodeTuple xs).length≤B) :
    let raw := Adaptive.part p (PKE.cost (base b E)) c j
    (machine p b S E B j ks).run (encodeTuple [st,encodeTuple [c,d]]) =
      (samples p b S E ks c d).map (fun xs => encodeTuple [raw,encodeTuple [d,encodeTuple xs,st]]) := by
  intro raw
  let q := encodeTuple [c,d]
  have hc : c.length≤B ∧ d.length≤B := by simp [GGM.length_encodeTuple'] at hq;omega
  have hr : raw.length≤B := by
    obtain ⟨xs,hn,hw,h⟩ := (VectorGuard.accepts ..).mp valid
    have he : GenericThresholdSig.ShareTape.parts (PKE.cost (base b E)) p.n c=xs := by
      rw [←h,←hn,GenericThresholdSig.ShareTape.parts_valid _ _ hw]
    change ((GenericThresholdSig.ShareTape.parts _ p.n c).getD j []).length≤B
    rw [he,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (show j.val<xs.length by rw [hn];exact j.isLt)]
    obtain ⟨l,r,eqn⟩ := List.mem_iff_append.mp (List.getElem_mem (show j.val<xs.length by rw [hn];exact j.isLt))
    have width := congrArg List.length (congrArg encodeTuple eqn)
    rw [h] at width
    simp [encodeTuple_append',encodeTuple_cons,MultiTapeTM.length_frame] at width
    simp only [Option.getD_some];omega
  have head := ThresholdCCAOpenRequest.law p B _ j st c d valid hs hq
  let batch := ThresholdDecOpenBatch.batch p b S E B ks (idM B)
  have run : batch.run q=(samples p b S E ks c d).map encodeTuple := by
    rw [show batch.run q=_ from ThresholdDecOpenBatch.batch_run p b S E B ks (idM B) c d hq hp,←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro xs hx
    exact run_idM _ _ (hv xs hx)
  have carry := ThresholdCCAResume.carry_run batch B q [raw,d,st] (by
    change q.length≤B at hq
    simp only [ThresholdCCAResume.cap,encodeTuple_cons,encodeTuple_nil,List.length_append,List.length_nil,MultiTapeTM.length_frame];omega)
  rw [run,PMF.map_comp] at carry
  rw [machine,Machine.run_andThenLin,Machine.run_andThenLin,head,PMF.pure_bind,carry,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro xs hx
  simp only [Function.comp_apply,Function.comp_def]
  exact ThresholdCCAPackets.law B .openCommit (encodeTuple xs) raw d st [] [] (hv xs hx) hr hc.2 hs (by simp) (by simp)

open MerkleBounds in
theorem cost {ι : Type} {z : ι → ℕ} (p : ι → ThresholdDec.Params) (b : ι → PKE.Params)
    (S : ι → Impl SecretSharing.sig) (E : ι → Impl PKE.sig) (B : ι → ℕ) (j : ∀ i,Fin (p i).n)
    (keys : ι → List Word) (hb : Poly z B) (hn : Poly z (fun i => (p i).n)) (hk : Poly z (fun i => (keys i).length))
    (hd : Poly z (fun i => ((GenericThresholdDecC.implementation (p i) (b i) (S i) (E i)).machine ThresholdDec.Alg.dec).cost))
    (hf : ∀ i f,f∈ThresholdSigningJobs.prefixes (ThresholdDec.paramsWord (p i)) (keys i) → f.length≤B i) :
    Poly z (fun i => (machine (p i) (b i) (S i) (E i) (B i) (j i) (keys i)).cost) := by
  have hj := hn.of_le (fun i => (j i).isLt.le)
  have head := ((const KM).mul ((((const 100000).mul ((hb.add hj).add (const 1))).add
    (hn.mul (((const 8).mul (hb.add (const 1))).add (const 6)))).pow 2)).of_le (fun i => ThresholdCCAOpenRequest.cost (B i) (p i).n (j i))
  have keep := ((const KM).mul ((hb.add (const 2)).pow 2)).of_le (fun i => cost_idM_le (B i))
  have batch := ThresholdDecOpenBatch.batch_cost p b S E B keys _ hb hk keep hd hf
  have last := ((const KM).mul (((const 100000).mul (hb.add (const 1))).pow 2)).of_le
    (fun i => ThresholdCCAPackets.cost (B i) .openCommit)
  exact GenericThresholdSig.KeyGenTape.seqCost (GenericThresholdSig.KeyGenTape.seqCost head
    (UniformCost.carry batch ((const 100).mul (hb.add (const 1))))) last

end Foundations.ThresholdCCAOpenPrepare
