import Definitions.Def_Foundations_BirthdayJobs
import Definitions.Def_Foundations_BirthdayUnpack
import Definitions.Def_Foundations_Impl_GenericThresholdDec_Wires
import Definitions.Def_Foundations_Impl_HashSign

namespace Foundations.BirthdayEvaluator
open SigabaNeo SigabaNeo.Tape.Prog Turing MultiTapeTM Cslib BirthdayRecordTape

def listBound (k B n : ℕ) := k*(2*BirthdayJobs.jobWidth B n+1)
noncomputable def hashM (I : Impl CRHash.sig) :=
  GenericThresholdDec.Wires.decoded (I.machine CRHash.Alg.hash)
noncomputable def step (I : Impl CRHash.sig) (B n : ℕ) :=
  Carry.onFirst (hashM I) (BirthdayJobs.jobWidth B n)
noncomputable def finish (k n t : ℕ) :=
  (BirthdayUnpack.machine k n t).andThenLin (BirthdaySearchMachine.machine k n t)
noncomputable def machine (I : Impl CRHash.sig) (B k n t : ℕ) :=
  (BirthdayJobs.machine B n k).andThenLin
    (GenericThresholdSig.MapTape.applyAll (step I B n) (finish k n t) (listBound k B n) k)

theorem hash_run (p : CRHash.Params) (I : Impl CRHash.sig) (key m : W) :
    (hashM I).run (encodeTuple [CRHash.paramsWord p,key,m]) =
      PMF.pure (HashSign.hashFn p I key m) := by
  rw [← HashSign.hash_eq,hashM,GenericThresholdDec.Wires.decoded_run]
  unfold CRHash.hash out1 Impl.run; rw [PMF.map_comp]; rfl

theorem job_le (B n : ℕ) (x m : W) (hx : x.length ≤ B) (hm : m.length = n) :
    (BirthdayJobs.job x m).length ≤ BirthdayJobs.jobWidth B n := by
  simp [BirthdayJobs.job,BirthdayJobs.jobWidth,BirthdayJobs.argWidth,hm]; omega

theorem step_run (p : CRHash.Params) (I : Impl CRHash.sig) (key m : W) (B n : ℕ)
    (hx : (encodeTuple [CRHash.paramsWord p,key]).length ≤ B) (hm : m.length = n) :
    (step I B n).run (BirthdayJobs.job (encodeTuple [CRHash.paramsWord p,key]) m) =
      PMF.pure (frame (HashSign.hashFn p I key m) ++ m) := by
  rw [step,BirthdayJobs.job,Carry.run_onFirst _ _ _ _ (job_le B n _ _ hx hm)]
  have eq : encodeTuple [CRHash.paramsWord p,key] ++ frame m = encodeTuple [CRHash.paramsWord p,key,m] := by
    simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [eq,hash_run,PMF.pure_map]

theorem list_le {B n k : ℕ} (x : W) (v : Fin k → Fin n → Bool) (hx : x.length ≤ B) :
    (encodeTuple (BirthdayJobs.jobs x v)).length ≤ listBound k B n := by
  induction k with
  | zero => simp [BirthdayJobs.jobs,listBound,encodeTuple_nil]
  | succ k ih =>
    have e : BirthdayJobs.jobs x v = BirthdayJobs.job x (List.ofFn (v 0)) :: BirthdayJobs.jobs x (Fin.tail v) :=
      List.ofFn_succ
    rw [e,encodeTuple_cons,List.length_append,MultiTapeTM.length_frame]
    have h := job_le B n x _ hx (List.length_ofFn (f := v 0))
    have h' := ih (Fin.tail v)
    simp only [listBound,Nat.succ_mul] at *; omega

theorem runs (p : CRHash.Params) (I : Impl CRHash.sig) (key : W) (B n k t : ℕ)
    (hx : (encodeTuple [CRHash.paramsWord p,key]).length ≤ B)
    (H : (Fin n → Bool) → Fin t → Bool)
    (hh : ∀ a, HashSign.hashFn p I key (List.ofFn a) = List.ofFn (H a)) :
    (machine I B k n t).run (encodeTuple [CRHash.paramsWord p,key]) =
    (Probability.PMF.iid (Probability.PMF.uniformOfFintype (Fin n → Bool)) k).map
      (fun v => BirthdaySearchMachine.select n t (BirthdayPacked.pack H v) (BirthdaySearchMachine.pairs k) []) := by
  let x := encodeTuple [CRHash.paramsWord p,key]
  have batch (j : ℕ) (v : Fin j → Fin n → Bool) :
      Threshold.seqPMF ((BirthdayJobs.jobs x v).map (step I B n).run) = PMF.pure (BirthdayUnpack.records H v) := by
    induction j with
    | zero => simp [BirthdayJobs.jobs,BirthdayUnpack.records,Threshold.seqPMF]
    | succ j ih =>
      have ej : BirthdayJobs.jobs x v = BirthdayJobs.job x (List.ofFn (v 0)) :: BirthdayJobs.jobs x (Fin.tail v) :=
        List.ofFn_succ
      have er : BirthdayUnpack.records H v = _ :: BirthdayUnpack.records H (Fin.tail v) := List.ofFn_succ
      rw [ej,er,List.map_cons]
      change ((step I B n).run _).bind (fun w => (Threshold.seqPMF _).map (List.cons w)) = _
      rw [step_run p I key _ B n hx (List.length_ofFn ..),hh,ih,PMF.pure_bind,PMF.pure_map]
  rw [machine,Machine.run_andThenLin,BirthdayJobs.law B n k _ hx,PMF.bind_map,← PMF.bind_pure_comp]
  congr 1
  funext v
  have hl : (BirthdayJobs.jobs x v).length = k := by simp [BirthdayJobs.jobs]
  change (GenericThresholdSig.MapTape.applyAll _ _ _ k).run (encodeTuple (BirthdayJobs.jobs x v)) = _
  conv_lhs => arg 1; arg 4; rw [← hl]
  rw [GenericThresholdSig.MapTape.applyAll_run _ _ _ _ (list_le x v hx),batch,PMF.pure_bind,
    finish,Machine.run_andThenLin,BirthdayUnpack.law,PMF.pure_bind,BirthdaySearchMachine.law _ _ _ _
      (BirthdayPacked.length_pack H v).le]
  rfl

end Foundations.BirthdayEvaluator
