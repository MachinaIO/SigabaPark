import Definitions.Def_Foundations_ThresholdDKGProofReceipt
import Definitions.Def_Foundations_NIZK
import Definitions.Def_Foundations_ThresholdDKGDistributedGame

/-! Recipient PKE provisioning followed by a key-dependent agenda of dealer
proofs. Each local transaction generates a fresh proof, rotates its frame
behind the public statement, and executes the supplied plain-model verifier.
One loop reuses the same prover and verifier for all recipient slots. -/
namespace Foundations.ThresholdDKGProofPipeline
open SigabaNeo Turing GenericThresholdSig GenericThresholdSig.MapTape GenericThresholdDec.Wires
open SigabaNeo.Tape.Prog (encodeTuple_cons encodeTuple_nil)
abbrev Word := List Bool
variable (R : SigmaProtocol.Relation) (a : NIProof.Params) (F : Impl NIProof.sig)
noncomputable def P := decoded (F.machine NIProof.Alg.prove)
noncomputable def V := decoded (F.machine NIProof.Alg.verify)
def arg (x : R.X) (y : R.Y) := encodeTuple [NIProof.paramsWord R a,R.encX x,R.encY y]
def tail (y : R.Y) := encodeTuple [NIProof.paramsWord R a,R.encY y]
def packet (xy : R.X × R.Y) := MultiTapeTM.frame (arg R a xy.1 xy.2) ++ tail R a xy.2
noncomputable def localM (B : ℕ) :=
  ((Carry.onFirst (P F) B).andThenLin (moveM (P F).time (B+2*(P F).time+1))).andThenLin (ThresholdDKGProofReceipt.machine (V F) (B+2*(P F).time+1))

theorem proof_run (x : R.X) (y : R.Y) : (P F).run (arg R a x y)=NIProof.prove a F x y := by
  rw [P,decoded_run,NIProof.prove,Glue.out1_eq_map _ _ (by decide)];rfl

theorem verify_run (y : R.Y) (π : Word) :
    (V F).run (tail R a y++MultiTapeTM.frame π)=NIProof.verify a F y π := by
  rw [V,decoded_run,NIProof.verify,Glue.out1_eq_map _ _ (by decide)]
  simp [tail,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

noncomputable def receipt (x : R.X) (y : R.Y) := (NIProof.prove a F x y).bind fun π =>
  (NIProof.verify a F y π).map fun bit => encodeTuple [bit,tail R a y++MultiTapeTM.frame π]

theorem local_run (B : ℕ) (xy : R.X × R.Y) (h : (packet R a xy).length≤B) :
    (localM F B).run (packet R a xy) =
      receipt R a F xy.1 xy.2 := by
  unfold receipt
  have ht : (tail R a xy.2).length≤B := by unfold packet at h; simp only [List.length_append] at h;omega
  rw [localM,Machine.run_andThenLin,Machine.run_andThenLin,packet,Carry.run_onFirst _ _ _ _ h,
    PMF.bind_map,PMF.bind_bind,←proof_run R a F]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro π hp
  have sz := MLoop.length_le_time_of_mem_run _ _ _ hp
  simp only [Function.comp_apply]
  rw [move_run _ _ _ _ sz (by simp [MultiTapeTM.length_frame];omega),PMF.pure_bind,ThresholdDKGProofReceipt.run _ _ _ (by simp [MultiTapeTM.length_frame];omega),verify_run]

noncomputable def provision (p : PKE.Params) (E : Impl PKE.sig) (n : ℕ) :=
  KeyGenTape.machine false (E.machine PKE.Alg.keyGen) (encodeTuple [PKE.paramsWord p]) n
noncomputable def machine (p : PKE.Params) (E : Impl PKE.sig) (n B J : ℕ) (plan finish : Machine) :=
  (provision p E n).andThenLin (plan.andThenLin (applyAll (localM F B) finish B J))

theorem pipeline (p : PKE.Params) (E : Impl PKE.sig) (n B J : ℕ) (plan finish : Machine)
    (agenda : List Key → PMF (List (R.X × R.Y)))
    (layout : ∀ ks∈(iid (PKE.keyGen p E) n).support, plan.run (KeyGenTape.encoded false ks)=
      (agenda ks).map (fun xs => encodeTuple (xs.map (packet R a))))
    (fit : ∀ ks∈(iid (PKE.keyGen p E) n).support,∀ xs∈(agenda ks).support,
      xs.length=J ∧ (encodeTuple (xs.map (packet R a))).length≤B)
    (input : Word) : (machine F p E n B J plan finish).run input =
      (iid (PKE.keyGen p E) n).bind fun ks => (agenda ks).bind fun xs =>
        (Threshold.seqPMF (xs.map fun z => receipt R a F z.1 z.2)).bind
          (fun vs => finish.run (encodeTuple vs)) := by
  have gen : PKE.keyGen p E = ((E.machine PKE.Alg.keyGen).run (encodeTuple [PKE.paramsWord p])).map
      GenericThresholdDec.KeyLoop.readKey := by simp only [PKE.keyGen,out2,Impl.run,PMF.map_comp];rfl
  rw [machine,Machine.run_andThenLin,provision,KeyGenTape.run_machine,←gen,PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro ks hk
  rw [Function.comp_apply,Machine.run_andThenLin,layout ks hk,PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro xs hx
  obtain ⟨len,cap⟩ := fit ks hk xs hx
  have batch := applyAll_run (localM F B) finish _ B cap
  simp only [List.length_map,len,List.map_map,Function.comp_def] at batch
  rw [Function.comp_apply,batch]
  congr 2
  apply List.map_congr_left
  intro xy hy
  apply local_run
  have member (w : Word) (l : List Word) (hw : w∈l) : w.length≤(encodeTuple l).length := by
    induction l with
    | nil => simp at hw
    | cons v vs ih =>
      rw [encodeTuple_cons,List.length_append,MultiTapeTM.length_frame]
      rcases List.mem_cons.mp hw with rfl|h
      · omega
      · have := ih h;omega
  exact (member _ _ (List.mem_map.mpr ⟨xy,hy,rfl⟩)).trans cap

end Foundations.ThresholdDKGProofPipeline
