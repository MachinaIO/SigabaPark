import Definitions.Def_Foundations_ThresholdExchangePackets

/-! # Local machines on both sides of one ordinary oracle transaction -/
namespace Foundations.ThresholdBatchTransaction
open SigabaNeo SigabaNeo.Tape.Prog Turing MultiTapeTM Cslib GGMHM MerkleBounds ElGamalM GlueP
open GenericThresholdSig (Word)
open ThresholdExchangePackets (run_packet)

noncomputable def prepare (M : Machine) (B : ℕ) :=
  ((ThresholdExchangePackets.machine B .start).andThenLin (Carry.onFirst M (6*B+3))).andThenLin
    (ThresholdExchangePackets.machine B .request)

noncomputable def finish (B j : ℕ) :=
  (ThresholdExchangePackets.machine B .reply).andThenLin (Carry.onFirst (ThresholdSplice.insertM (4*B+2) B j) (10*B+6))

theorem prepare_run (M : Machine) (B : ℕ) (st m : Word) (hs : st.length≤B) (hm : m.length≤B)
    (hw : ∀ w ∈ (M.run m).support,w.length≤B) :
    (prepare M B).run (encodeTuple [st,m]) =
      (M.run m).map (fun w => encodeTuple [m,encodeTuple [w,st]]) := by
  have a := run_packet B .start st m [] hs hm (by simp)
  simp only [ThresholdExchangePackets.fields,ThresholdExchangePackets.result] at a
  have b := Carry.run_onFirst M (6*B+3) m (encodeTuple [m,st]) (by simp [GGM.length_encodeTuple'];omega)
  rw [prepare,Machine.run_andThenLin,Machine.run_andThenLin,a,PMF.pure_bind]
  change ((Carry.onFirst M (6*B+3)).run (frame m++encodeTuple [m,st])).bind _ = _
  rw [b,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w h
  exact run_packet B .request w m st (hw w h) hm hs

theorem finish_run (B : ℕ) (l r : List Word) (a st : Word) (ha : a.length≤B) (hs : st.length≤B)
    (hv : (encodeTuple (l++r)).length≤B) (hl : ∀ x ∈ l,x.length≤B) :
    (finish B l.length).run (frame a++encodeTuple [encodeTuple (l++r),st]) =
      PMF.pure (encodeTuple [encodeTuple (l++a::r),st]) := by
  let v := encodeTuple (l++r)
  have h := run_packet B .reply a v st ha hv hs
  simp only [ThresholdExchangePackets.fields,ThresholdExchangePackets.result] at h
  have small : (encodeTuple [a,v]).length≤4*B+2 := by simp [GGM.length_encodeTuple'];change v.length≤B at hv;omega
  have carry := Carry.run_onFirst (ThresholdSplice.insertM (4*B+2) B l.length) (10*B+6)
    (encodeTuple [a,v]) (encodeTuple [st]) (by
      have t : (encodeTuple [st]).length=2*st.length+1 := by simp [GGM.length_encodeTuple']
      rw [List.length_append,MultiTapeTM.length_frame,t];omega)
  change (finish B l.length).run (encodeTuple [a,v,st])=_
  rw [finish,Machine.run_andThenLin,h,PMF.pure_bind]
  change (Carry.onFirst _ _).run (frame (encodeTuple [a,v])++encodeTuple [st])=_
  rw [carry,ThresholdSplice.insert_run _ _ _ _ _ ha hl small,PMF.pure_map]
  rfl

noncomputable def localSign (b : Signature.Params) (S : Impl Signature.sig) (B : ℕ) (keys : List Word) :=
  ThresholdSigningJobs.batch b S (idM B) B keys

theorem local_sign (b : Signature.Params) (S : Impl Signature.sig) (B : ℕ) (keys : List Word) (m : Word)
    (hf : ∀ f ∈ ThresholdSigningJobs.prefixes (Signature.paramsWord b) keys,f.length≤B) (hm : m.length≤B)
    (hc : keys.length*(2*Signature.cost S+1)≤B) :
    (localSign b S B keys).run m =
      (Threshold.seqPMF (keys.map (fun sk => Signature.sign b S sk m))).map encodeTuple := by
  rw [localSign,ThresholdSigningJobs.batch_run _ _ _ _ _ _ hf hm,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro ws hw
  have h := GenericThresholdSig.seq_valid (fun sk => Signature.sign b S sk m)
    (fun _ w => w.length≤Signature.cost S) keys (fun sk _ w h => GenericThresholdSig.SignTape.width b S sk m w h) ws hw
  have bound := GenericThresholdDec.tuple_bound ws keys.length (Signature.cost S) h.1.le (by
    intro w hmem
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hmem
    have hi' : i<keys.length := by omega
    have mem : (keys[i],ws[i])∈keys.zip ws := List.mem_iff_getElem.mpr ⟨i,by simp;omega,by simp⟩
    simpa [←he] using h.2 _ mem)
  exact run_idM B _ (bound.trans hc)

theorem prepare_cost {ι : Type} {z : ι → ℕ} {M : ι → Machine} {B : ι → ℕ}
    (hm : Poly z (fun i => (M i).cost)) (hb : Poly z B) : Poly z (fun i => (prepare (M i) (B i)).cost) := by
  have packets (f) := ((const KM).mul (((const 200).mul (hb.add (const 1))).pow 2)).of_le
    (fun i => ThresholdExchangePackets.cost (B i) f)
  have carry := GenericThresholdDec.UniformCost.carry hm (((const 6).mul hb).add (const 3))
  exact GenericThresholdSig.KeyGenTape.seqCost (GenericThresholdSig.KeyGenTape.seqCost (packets .start) carry) (packets .request)

theorem finish_cost {ι : Type} {z : ι → ℕ} {B j : ι → ℕ}
    (hb : Poly z B) (hj : Poly z j) : Poly z (fun i => (finish (B i) (j i)).cost) := by
  have packets := ((const KM).mul (((const 200).mul (hb.add (const 1))).pow 2)).of_le
    (fun i => ThresholdExchangePackets.cost (B i) .reply)
  have hn := ((const 4).mul hb).add (const 2)
  have left := (const 40).mul ((hn.add hb).add (const 1))
  have right := (hj.add (const 1)).mul (((const 20).mul hb).add (const 30))
  have ins := ((const (KM+6*3^42*65*241)).mul ((left.add right).pow 2)).of_le
    (fun i => ThresholdSplice.insert_cost (4*B i+2) (B i) (j i))
  exact GenericThresholdSig.KeyGenTape.seqCost packets (GenericThresholdDec.UniformCost.carry ins (((const 10).mul hb).add (const 6)))

end Foundations.ThresholdBatchTransaction
