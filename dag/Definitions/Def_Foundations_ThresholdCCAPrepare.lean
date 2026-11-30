import Definitions.Def_Foundations_ThresholdCCAResume
import Definitions.Def_Foundations_ThresholdDecCipherBatch

/-! # Sampling the sharing exactly once for the ordinary request and the local ciphertext batch -/
namespace Foundations.ThresholdCCAPrepare
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing GGMHM GenericThresholdDec GenericThresholdDecC
open GenericThresholdSig (Word)
open ThresholdCCAResume (carry cap carry_run)
open ThresholdCCAPackets (Form)

noncomputable def request (p : ThresholdDec.Params) (k : ℕ) (j : Fin p.n) (w d : Word) :=
  encodeTuple [encodeTuple [d,Threshold.share p.n w (j+1)],encodeTuple [d,Hybrid.fill k]]

noncomputable def draws (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig) (k : ℕ)
    (j : Fin p.n) (L : Finset ℕ) (pk w d : Word) :=
  Hybrid.batch p b E pk d (fun i => Hybrid.component k j L i (Threshold.share p.n w i))

noncomputable def shared (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig) (B k : ℕ) (j : Fin p.n) :=
  ((((ThresholdCCAPackets.machine B .request).andThenLin (carry (ThresholdCCARequest.machine B k p.n j) B)).andThenLin
    (ThresholdCCAPackets.machine B .ciphers)).andThenLin
    (carry (Wires.decoded (ThresholdDecCipherBatch.machine p b E k j B)) B)).andThenLin
      (ThresholdCCAPackets.machine B .commit)

noncomputable def machine (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (B k : ℕ) (j : Fin p.n) :=
  (carry (Wires.decoded (S.machine SecretSharing.Alg.share)) B).andThenLin (shared p b E B k j)

structure Fits (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig) (B k : ℕ)
    (j : Fin p.n) (L : Finset ℕ) (ks : List Word) (w d st : Word) : Prop where
  authorized : Threshold.IsIndexSet p.n (p.t-1) L
  len : ks.length=p.n
  keys : ∀ v∈ks,v.length≤B
  pk : (encodeTuple ks).length≤B
  setWidth : (encFinset L).length≤B
  ad : d.length≤B
  state : st.length≤B
  pw : (PKE.paramsWord b).length≤B
  word : w.length≤B
  kWidth : k≤B
  sharing : ∃ xs : List Word,xs.length=p.n ∧ encodeTuple xs=w ∧ ∀ a∈xs,a.length=k
  masked : (ThresholdDecMask.masked p.n k j L w).length≤B
  lr : (request p k j w d).length≤B
  vector : ∀ cs ∈ (draws p b E k j L (encodeTuple ks) w d).support,(encodeTuple cs).length≤B

theorem shared_law (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig) (B k : ℕ) (j : Fin p.n)
    (L : Finset ℕ) (ks : List Word) (w d st : Word) (h : Fits p b E B k j L ks w d st) :
    (shared p b E B k j).run (encodeTuple [w,encodeTuple ks,encFinset L,d,st]) =
      (draws p b E k j L (encodeTuple ks) w d).map (fun cs =>
        encodeTuple [request p k j w d,encodeTuple [encodeTuple cs,d,st]]) := by
  let pk := encodeTuple ks
  let set := encFinset L
  let req := request p k j w d
  have z : ([] : Word).length≤B := Nat.zero_le _
  have packet := ThresholdCCAPackets.law B .request w pk set d st [] h.word h.pk h.setWidth h.ad h.state z
  have packet2 := ThresholdCCAPackets.law B .ciphers req w pk set d st h.lr h.word h.pk h.setWidth h.ad h.state
  have lr := carry_run (ThresholdCCARequest.machine B k p.n j) B (encodeTuple [d,w]) [w,pk,set,d,st] (by
    have hw := h.word;have hd := h.ad;have hpk := h.pk;have hL := h.setWidth;have hs := h.state
    change pk.length≤B at hpk;change set.length≤B at hL
    simp only [cap,encodeTuple_cons,encodeTuple_nil,List.length_append,List.length_nil,MultiTapeTM.length_frame];omega)
  have lrEq : (ThresholdCCARequest.machine B k p.n j).run (encodeTuple [d,w])=PMF.pure req := by
    obtain ⟨xs,hn,e,hx⟩ := h.sharing
    subst w
    exact ThresholdCCARequest.request B k p.n j xs d hn h.word h.ad h.kWidth hx
  rw [lrEq,PMF.pure_map] at lr
  let job := encodeTuple [encodeTuple [set,w],pk,d]
  let batch := ThresholdDecCipherBatch.machine p b E k j B
  let μ := draws p b E k j L pk w d
  have localBatch : (Wires.decoded batch).run job=μ.map encodeTuple := by
    rw [Wires.decoded_run,ThresholdDecCipherBatch.law p b E k j B _ L ks d w h.authorized h.len h.keys h.pk h.setWidth
      h.ad h.pw h.word h.sharing h.masked,PMF.map_comp]
    simp only [Function.comp_def,PRFMAC.dec1_encodeTuple_single]
    rfl
  have hv := carry_run (Wires.decoded batch) B job [req,d,st] (by
    have hw := h.word;have hd := h.ad;have hpk := h.pk;have hL := h.setWidth;have hs := h.state;have hr := h.lr
    change req.length≤B at hr;change pk.length≤B at hpk;change set.length≤B at hL
    simp only [job,cap,encodeTuple_cons,encodeTuple_nil,List.length_append,List.length_nil,MultiTapeTM.length_frame];omega)
  rw [localBatch,PMF.map_comp] at hv
  simp only [ThresholdCCAPackets.input,ThresholdCCAPackets.output] at packet packet2
  rw [shared,Machine.run_andThenLin,Machine.run_andThenLin,Machine.run_andThenLin,Machine.run_andThenLin,
    packet,PMF.pure_bind,lr,PMF.pure_bind,packet2,PMF.pure_bind,hv,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro cs hcs
  simp only [Function.comp_apply] at *
  simpa only [ThresholdCCAPackets.input,ThresholdCCAPackets.output] using ThresholdCCAPackets.law B .commit (encodeTuple cs) req d st [] [] (h.vector cs hcs) h.lr h.ad h.state z z

theorem law (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (B k : ℕ) (j : Fin p.n) (L : Finset ℕ) (ks : List Word) (m d st : Word)
    (good : ∀ w ∈ (SecretSharing.share (Z:=words) (sp p) S m).support,Fits p b E B k j L ks w d st)
    (sz : (encodeTuple [encodeTuple [SecretSharing.paramsWord words (sp p),m],encodeTuple ks,encFinset L,d,st]).length≤cap B) :
    (machine p b S E B k j).run
      (encodeTuple [encodeTuple [SecretSharing.paramsWord words (sp p),m],encodeTuple ks,encFinset L,d,st]) =
      (SecretSharing.share (Z:=words) (sp p) S m).bind (fun w =>
        (draws p b E k j L (encodeTuple ks) w d).map (fun cs =>
          encodeTuple [request p k j w d,encodeTuple [encodeTuple cs,d,st]])) := by
  let sw := encodeTuple [SecretSharing.paramsWord words (sp p),m]
  have shareLaw : (Wires.decoded (S.machine SecretSharing.Alg.share)).run sw=SecretSharing.share (Z:=words) (sp p) S m := by
    rw [Wires.decoded_run];unfold SecretSharing.share out1 Impl.run;rw [PMF.map_comp];rfl
  rw [machine,Machine.run_andThenLin,carry_run _ _ sw _ sz,shareLaw,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  simp only [Function.comp_apply]
  exact shared_law p b E B k j L ks w d st (good w hw)

open MerkleBounds in
theorem cost {ι : Type} {z : ι → ℕ} (p : ι → ThresholdDec.Params) (b : ι → PKE.Params)
    (S : ι → Impl SecretSharing.sig) (E : ι → Impl PKE.sig) (B k : ι → ℕ) (j : ∀ i,Fin (p i).n)
    (hb : Poly z B) (hk : Poly z k) (hn : Poly z (fun i => (p i).n)) (hpw : Poly z (fun i => (PKE.paramsWord (b i)).length))
    (hs : Poly z (fun i => ((S i).machine SecretSharing.Alg.share).cost)) (he : Poly z (fun i => PKE.cost (E i))) :
    Poly z (fun i => (machine (p i) (b i) (S i) (E i) (B i) (k i) (j i)).cost) := by
  have c := (const 100).mul (hb.add (const 1))
  have packet (f : Form) := ((const KM).mul (((const 100000).mul (hb.add (const 1))).pow 2)).of_le
    (fun i => ThresholdCCAPackets.cost (B i) f)
  have jn := hn.of_le (fun i => (j i).isLt.le)
  have size := ((((const 200).mul (hb.add (const 1))).add (hn.mul (((const 8).mul (hb.add (const 1))).add (const 6)))).add
    ((const 2).mul (hk.add jn))).add (const 30)
  have lr := ((const KM).mul (size.pow 2)).of_le (fun i => ThresholdCCARequest.cost (B i) (k i) (p i).n (j i))
  have cipher := ThresholdDecCipherBatch.cost p b E k (fun i => (j i).val) B hn hk hb hpw he
  exact GenericThresholdSig.KeyGenTape.seqCost (UniformCost.carry (UniformCost.decoded hs) c)
    (GenericThresholdSig.KeyGenTape.seqCost (GenericThresholdSig.KeyGenTape.seqCost
      (GenericThresholdSig.KeyGenTape.seqCost (GenericThresholdSig.KeyGenTape.seqCost (packet .request)
        (UniformCost.carry lr c)) (packet .ciphers)) (UniformCost.carry (UniformCost.decoded cipher) c)) (packet .commit))

end Foundations.ThresholdCCAPrepare
