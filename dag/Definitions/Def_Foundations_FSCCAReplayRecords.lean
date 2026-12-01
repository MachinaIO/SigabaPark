import Definitions.Def_Foundations_FSCCACoupledOutput
import CslibFrontier.Probability.IID

/-! # Joint saved-prefix replay records for the ROM parallel-CCA game
Every selected original response is retained together with the retry result. Erasing
the records recovers the original failure monitor. The bound is over the joint law
of the actual key, stopped batch and replayed responses. -/
namespace Foundations.FSCCAReplayRecords
open SigabaNeo Cslib ROM FSElGamalPublicBatch FSCCASaved FSCCABatchResume
open Cslib.Probability.PMF
open scoped ENNReal
structure Record where
  fields : Option (Word × Word × Word × Option FSMultiReplay.Reply)
def Record.skipped : Record := ⟨none⟩
def Record.attempted (point challenge response : Word) (retry : Option FSMultiReplay.Reply) : Record :=
  ⟨some (point,challenge,response,retry)⟩
theorem Record.attempted.inj {p c z q d w : Word} {r s : Option FSMultiReplay.Reply}
    (eq : Record.attempted p c z r=Record.attempted q d w s) : p=q ∧ c=d ∧ z=w ∧ r=s := by
  simpa [Record.attempted] using congrArg Record.fields eq
@[simp] theorem Record.attempted_ne_skipped (p c z : Word) (r : Option FSMultiReplay.Reply) :
    Record.attempted p c z r≠Record.skipped := by intro h;cases h
@[simp] theorem Record.skipped_ne_attempted (p c z : Word) (r : Option FSMultiReplay.Reply) :
    Record.skipped≠Record.attempted p c z r := fun h => Record.attempted_ne_skipped p c z r h.symm
def missed (r : Record) : Bool := r.fields.elim false (fun x => x.2.2.2.isNone)
variable (h : ROM.Params) (p : PKE.Params) (I : ROMPKE.Implementation) (b : Bool)
variable (f : Word → Word → Word → List Word → Option Word)

noncomputable def sample (pk : Word) (n : ℕ) (seen : Seen) : Option Fr → PMF Record
  | none => PMF.pure .skipped
  | some fr =>
    match seen.bind (f pk fr.1.1.2 fr.2) with
    | none => PMF.pure .skipped
    | some z =>
      let row := FSMultiReplay.row h.outLen (FSSavedRows.cont (observed h p I b pk FSCCAPublicReplay.dummy)
        (fresh h) install (FSCCASaved.select (f pk)) (.inr fr.1))
      (FSReplayFailure.again row fr.2 n).map (Record.attempted fr.1.1.2 fr.2 z)

theorem indicator (pk : Word) (n : ℕ) (seen : Seen) (fr : Option Fr) :
    (sample h p I b f pk n seen fr).map missed=trial h p I b pk (f pk) n seen fr := by
  cases fr with
  | none => simp [sample,trial,missed,Record.skipped]
  | some fr =>
    cases e : seen.bind (f pk fr.1.1.2 fr.2) <;>
      simp [sample,trial,e,FSReplayFailure.monitor,PMF.map_comp,Function.comp_def,missed,Record.skipped,Record.attempted]

private theorem mapVec {α β : Type} (g : α → β) : ∀ {k : ℕ} (v : Fin k → PMF α),
    (piFin v).map (fun x i => g (x i))=piFin (fun i => (v i).map g)
  | 0,v => by simp [piFin]; congr 1;funext i;exact Fin.elim0 i
  | k+1,v => by
    rw [piFin,piFin,PMF.map_bind,PMF.bind_map]
    apply congrArg (PMF.bind _);funext a
    rw [←mapVec g (fun i => v i.succ)]
    simp only [Function.comp_apply,PMF.map_comp]
    apply congrArg (fun f => PMF.map f _);funext x i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

noncomputable def records (A : Machine 3) (n : ℕ) :=
  (ROMPKE.keyGen h p I empty).bind fun k =>
    (FSCCABatchResume.pause h p I b k.1.1 (A.machine.runOracle A.time (PKE.view p k.1.1)) ⟨false,[],k.2⟩).bind fun r =>
      piFin (fun i : Fin A.time => sample h p I b f k.1.1 n (logOf r).1 (eligible h r.2[i.val]?))

theorem erased (A : Machine 3) (n : ℕ) :
    (records h p I b f A n).map (fun v i => missed (v i))=(FSCCACoupledOutput.coupled h p I b f A n).map Prod.snd := by
  unfold records FSCCACoupledOutput.coupled
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,mapVec,indicator]
  apply congrArg (PMF.bind _);funext k
  apply congrArg (PMF.bind _);funext r
  have constant {α β : Type} (μ : PMF α) (b : β) : μ.map (fun _ => b)=PMF.pure b := PMF.bind_const ..
  simp only [constant,PMF.bind_pure]
  apply PMF.ext;intro v
  simp [FSCCACoupledOutput.flags,piFin_apply,Cslib.Probability.PMF.pi_apply]

theorem bound (A : Machine 3) (n : ℕ) :
    (records h p I b f A n).toOuterMeasure {v | ∃ i,missed (v i)=true} ≤
      A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ)) := by
  change (records h p I b f A n).toOuterMeasure ((fun v i => missed (v i)) ⁻¹' {v | ∃ i,v i=true})≤_
  rw [←PMF.toOuterMeasure_map_apply,erased,PMF.toOuterMeasure_map_apply]
  exact FSCCACoupledOutput.bound h p I b f A n
end Foundations.FSCCAReplayRecords
