import Definitions.Def_Foundations_ThresholdDecMaskMachine
import Definitions.Def_Foundations_Impl_GenericThresholdDec_Cost

/-! # Local encryption batch driven by the corruption set in the CCA session -/
namespace Foundations.ThresholdDecCipherBatch
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib GGMHM GenericThresholdDec GenericThresholdDecC
open GenericThresholdSig (Word)
open Threshold (share)

noncomputable def machine (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig) (k r B : ℕ) :=
  ((Carry.onFirst (ThresholdDecMask.machine p.n k r B) (16*B+16)).andThenLin
    (EncryptJobs.machine B p.n (PKE.paramsWord b))).andThenLin (EncryptBatch.machine p E (Encryption.budget B p.n))

theorem local_law (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig) (k r : ℕ) (L : Finset ℕ)
    (pk d w : Word) :
    components p b E pk d (ThresholdDecMask.masked p.n k r L w)=
    Hybrid.batch p b E pk d (fun i => Hybrid.component k r L i (share p.n w i)) := by
  unfold components Hybrid.batch
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [ThresholdDecMask.masked,KeyAverage.packed_share]

theorem law (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig) (k r B t : ℕ) (L : Finset ℕ)
    (ks : List Word) (d w : Word) (auth : Threshold.IsIndexSet p.n t L) (hn : ks.length=p.n)
    (hkeys : ∀ x ∈ ks,x.length≤B) (hpk : (encodeTuple ks).length≤B) (hset : (encFinset L).length≤B)
    (hd : d.length≤B) (hb : (PKE.paramsWord b).length≤B) (hw : w.length≤B)
    (sw : ∃ xs : List Word,xs.length=p.n ∧ encodeTuple xs=w ∧ ∀ x ∈ xs,x.length=k)
    (hmask : (ThresholdDecMask.masked p.n k r L w).length≤B) :
    (machine p b E k r B).run (encodeTuple [encodeTuple [encFinset L,w],encodeTuple ks,d]) =
      (Hybrid.batch p b E (encodeTuple ks) d (fun i => Hybrid.component k r L i (share p.n w i))).map
        (fun cs => encodeTuple [encodeTuple cs]) := by
  let masked := ThresholdDecMask.masked p.n k r L w
  have l1 : (encodeTuple [encFinset L,w]).length≤4*B+2 := by simp [GGM.length_encodeTuple'];omega
  have l2 : (encodeTuple [encodeTuple ks,d]).length≤4*B+2 := by
    simp only [encodeTuple_cons,List.length_append,MultiTapeTM.length_frame,encodeTuple_nil,List.length_nil];omega
  have carry := Carry.run_onFirst (ThresholdDecMask.machine p.n k r B) (16*B+16)
    (encodeTuple [encFinset L,w]) (encodeTuple [encodeTuple ks,d])
    (by rw [List.length_append,MultiTapeTM.length_frame];omega)
  rw [ThresholdDecMask.mask_run p.n k r B t L w auth hset hw sw,PMF.pure_map] at carry
  rw [machine,Machine.run_andThenLin,Machine.run_andThenLin,encodeTuple_cons,carry,PMF.pure_bind,←encodeTuple_cons,
    EncryptJobs.machine_run _ _ _ _ _ _ hn hkeys hpk hmask hd hb,PMF.pure_bind,
    EncryptBatch.machine_run _ _ _ _ _ _ _ (Encryption.args_bound _ _ _ _ _ _ hn hkeys hmask hd hb),local_law]

theorem masked_len (n k r : ℕ) (L : Finset ℕ) (w : Word)
    (hw : ∀ i : Fin n,(share n w (i+1)).length=k) :
    (ThresholdDecMask.masked n k r L w).length≤n*(2*k+1) := by
  apply tuple_bound _ _ _ (by simp)
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  unfold Hybrid.component
  split <;> simp [Hybrid.fill,hw]

open MerkleBounds in
theorem cost {ι : Type} {z : ι → ℕ} (p : ι → ThresholdDec.Params) (b : ι → PKE.Params) (E : ι → Impl PKE.sig)
    (k r B : ι → ℕ) (hn : Poly z (fun i => (p i).n)) (hk : Poly z k) (hb : Poly z B)
    (hpw : Poly z (fun i => (PKE.paramsWord (b i)).length)) (he : Poly z (fun i => PKE.cost (E i))) :
    Poly z (fun i => (machine (p i) (b i) (E i) (k i) (r i) (B i)).cost) := by
  have bb := hb.add (const 1)
  have size := (((const 30).mul bb).add (hn.mul ((const 40).mul ((hn.add hk).add (const 1))))).add (const 4)
  have mask := ((const KM).mul (size.pow 2)).of_le (fun i => ThresholdDecMask.mask_cost (p i).n (k i) (r i) (B i))
  have carry := UniformCost.carry mask (((const 16).mul hb).add (const 16))
  have jobs := ((const KM).mul (((((const 1000).mul (hn.add (const 1))).mul bb).add hpw).pow 2)).of_le
    (fun i => MachineBounds.jobs_cost (B i) (p i).n (PKE.paramsWord (b i)))
  have em := he.of_le (f:=fun i => ((E i).machine PKE.Alg.enc).cost) (by intro i;unfold PKE.cost Machine.cost;omega)
  have lim := hn.mul (((const 2).mul he).add (const 1))
  have emit := ((const (KM+6*3^42*65*241)).mul (((const 20).mul (lim.add (const 1))).pow 2)).of_le
    (fun i => Wires.emit_cost false ((p i).n*(2*PKE.cost (E i)+1)))
  have batch := GenericThresholdSig.BlameTape.map_cost (UniformCost.decoded em) emit (hn.mul ((const 40).mul bb)) hn
  exact GenericThresholdSig.KeyGenTape.seqCost (GenericThresholdSig.KeyGenTape.seqCost carry jobs) batch

end Foundations.ThresholdDecCipherBatch
