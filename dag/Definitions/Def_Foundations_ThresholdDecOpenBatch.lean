import Definitions.Def_Foundations_ThresholdSigningJobs
import Definitions.Def_Foundations_ThresholdDecServerView

/-! # Local decryption of an adversarial ciphertext at all auxiliary servers -/
namespace Foundations.ThresholdDecOpenBatch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib ElGamalM GGMHM GlueP
open GenericThresholdSig (Word Key)
open GenericThresholdDecC
open ThresholdSigningJobs (prefixes job)

def unbox (B : ℕ) : Prog 42 := frmL 41 B [1,2] ⨾ mvL 41 3 B

theorem shape (B : ℕ) : (unbox B).LoopFree ∧ (unbox B).CoinFree :=
  ⟨⟨lf_frmL ..,lf_mvL ..⟩,SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_mvL ..)⟩

noncomputable def flatten (B : ℕ) := parseM [1,2,3] (unbox B) (B+1) (6*B+3)

theorem flatten_run (B : ℕ) (a b c : Word) (ha : a.length≤B) (hb : b.length≤B) (hc : c.length≤B) :
    (flatten B).run (encodeTuple [a,b,c])=PMF.pure (encodeTuple [a,b]++c) := by
  rw [flatten,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro w h;simp at h;rcases h with rfl|rfl|rfl <;> omega)
    (by simp [GGM.length_encodeTuple'];omega)]
  simp only [unbox,run_seq]
  rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [ld,updApp] <;> omega),
      run_mvL (by decide)]
  simp [clrL,ld,updApp,List.take_of_length_le hc]

theorem flatten_cost (B : ℕ) : (flatten B).cost≤KM*(100*(B+1))^2 := by
  apply (cost_parseM_le [1,2,3] (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [unbox,pcount,pcount_frmL,pcount_mvL];omega

noncomputable def single (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (B : ℕ) :=
  (flatten B).andThenLin (GenericThresholdDec.Wires.decoded ((implementation p b S E).machine ThresholdDec.Alg.dec))

theorem single_run (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (B : ℕ) (sk c d : Word) (ha : (ThresholdDec.paramsWord p).length≤B) (hb : sk.length≤B)
    (hc : (encodeTuple [c,d]).length≤B) :
    (single p b S E B).run (encodeTuple [ThresholdDec.paramsWord p,sk,encodeTuple [c,d]]) =
      ThresholdDec.dec p (implementation p b S E) sk c d := by
  rw [single,Machine.run_andThenLin,flatten_run _ _ _ _ ha hb hc,PMF.pure_bind,GenericThresholdDec.Wires.decoded_run,
    ThresholdDec.dec,Glue.out1_eq_map _ _ (by rfl) _ _]
  simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]

noncomputable def batch (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (B : ℕ) (serverKeys : List Word) (Q : Machine) :=
  (ThresholdSigningJobs.prep B (prefixes (ThresholdDec.paramsWord p) serverKeys)).andThenLin
    (GenericThresholdSig.MapTape.applyAll (single p b S E B) Q (ThresholdSigningJobs.capacity B serverKeys.length) serverKeys.length)

private theorem map_jobs (pw c d : Word) (B : ℕ) (serverKeys : List Word) (Q one : Machine)
    (D : Word → PMF Word) (hc : (encodeTuple [c,d]).length≤B)
    (hp : ∀ f ∈ prefixes pw serverKeys,f.length≤B)
    (H : ∀ sk,pw.length≤B → sk.length≤B → one.run (encodeTuple [pw,sk,encodeTuple [c,d]])=D sk) :
    ((ThresholdSigningJobs.prep B (prefixes pw serverKeys)).andThenLin
      (GenericThresholdSig.MapTape.applyAll one Q (ThresholdSigningJobs.capacity B serverKeys.length) serverKeys.length)).run
      (encodeTuple [c,d]) = (Threshold.seqPMF (serverKeys.map D)).bind
        (fun ws => Q.run (encodeTuple ws)) := by
  let fs := prefixes pw serverKeys
  let xs := fs.map (job · (encodeTuple [c,d]))
  have hn : xs.length=serverKeys.length := by simp [xs,fs,prefixes]
  have hlen : (encodeTuple xs).length ≤ ThresholdSigningJobs.capacity B serverKeys.length := by
    have h := GenericThresholdDec.tuple_bound xs serverKeys.length (3*B+1) hn.le (by
      intro x hx; obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
      have := hp f hf;simp [job,MultiTapeTM.length_frame];omega)
    unfold ThresholdSigningJobs.capacity
    exact h.trans_eq (by ring)
  have eqn : xs.map one.run=serverKeys.map (fun sk => D sk) := by
    simp only [xs,fs,prefixes,List.map_map]
    apply List.map_congr_left
    intro sk hsk
    have h := hp (encodeTuple [pw,sk]) (List.mem_map.mpr ⟨sk,hsk,rfl⟩)
    simp only [encodeTuple_cons,List.length_append,MultiTapeTM.length_frame,encodeTuple_nil,List.length_nil] at h
    have arg : job (encodeTuple [pw,sk]) (encodeTuple [c,d]) =
        encodeTuple [pw,sk,encodeTuple [c,d]] := by
      simp [job,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
    simp only [Function.comp_apply]
    rw [arg]
    exact H sk (by omega) (by omega)
  have draw := GenericThresholdSig.MapTape.applyAll_run one Q xs (ThresholdSigningJobs.capacity B serverKeys.length) hlen
  rw [hn,eqn] at draw
  rw [Machine.run_andThenLin,ThresholdSigningJobs.prep_run _ _ _ hp hc,PMF.pure_bind]
  exact draw

theorem batch_run (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (B : ℕ) (serverKeys : List Word) (Q : Machine) (c d : Word) (hc : (encodeTuple [c,d]).length≤B)
    (hp : ∀ f ∈ prefixes (ThresholdDec.paramsWord p) serverKeys,f.length≤B) :
    (batch p b S E B serverKeys Q).run (encodeTuple [c,d]) =
      (Threshold.seqPMF (serverKeys.map (fun sk => ThresholdDec.dec p (implementation p b S E) sk c d))).bind
        (fun ws => Q.run (encodeTuple ws)) := by
  exact map_jobs _ _ _ _ _ _ _ _ hc hp (fun sk h₁ h₂ => single_run p b S E B sk c d h₁ h₂ hc)

open MerkleBounds in
theorem batch_cost {ι : Type} {z : ι → ℕ} (p : ι → ThresholdDec.Params) (b : ι → PKE.Params)
    (S : ι → Impl SecretSharing.sig) (E : ι → Impl PKE.sig) (B : ι → ℕ) (keys : ι → List Word) (Q : ι → Machine)
    (hB : Poly z B) (hn : Poly z (fun i => (keys i).length)) (hq : Poly z (fun i => (Q i).cost))
    (hd : Poly z (fun i => ((implementation (p i) (b i) (S i) (E i)).machine ThresholdDec.Alg.dec).cost))
    (hf : ∀ i f,f ∈ prefixes (ThresholdDec.paramsWord (p i)) (keys i) → f.length≤B i) :
    Poly z (fun i => (batch (p i) (b i) (S i) (E i) (B i) (keys i) (Q i)).cost) := by
  have hsingle := GenericThresholdSig.KeyGenTape.seqCost
    (((const KM).mul (((const 100).mul (hB.add (const 1))).pow 2)).of_le (fun i => flatten_cost (B i)))
    (GenericThresholdDec.UniformCost.decoded hd)
  have draws := GenericThresholdSig.BlameTape.map_cost hsingle hq (hn.mul (((const 6).mul hB).add (const 3))) hn
  have scale := (hB.add (hn.mul (((const 30).mul hB).add (const 20)))).add (const 4)
  have prep := ((const (KM+6*3^42*65*241)).mul (scale.pow 2)).of_le
    (f:=fun i => (ThresholdSigningJobs.prep (B i) (prefixes (ThresholdDec.paramsWord (p i)) (keys i))).cost)
    (fun i => by simpa [prefixes] using ThresholdSigningJobs.prep_cost (B i) _ (hf i))
  exact GenericThresholdSig.KeyGenTape.seqCost prep draws

end Foundations.ThresholdDecOpenBatch
