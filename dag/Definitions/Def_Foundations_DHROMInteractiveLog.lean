import Definitions.Def_Foundations_DHROMDecisionHash
import Definitions.Def_Foundations_DHDecisionScan

/-! # Transcript of a ROM client interleaving live DH decision calls
The client records only queries submitted on its public hash channel.
It forwards every request and reuses the actual reply, including those
to either interactive decision port. The shadow log is the actual ROM
public log on every supported execution. -/
namespace Foundations.DHROMInteractiveLog
open SigabaNeo Cslib ROM DHROMDecisionHash DHSigncryptionROM DLog
variable {k : ℕ}
abbrev Client (k : ℕ) (α : Type) := ProbOracleComp (fun _ : Fin (k+1) × Word => Word) α
def recordCalls {α : Type} : Client k α → List Word → Client k (α × List Word)
  | .pure a,l => pure (a,l)
  | .liftBind (.inl n) next,l => .liftBind (.inl n) (fun b => recordCalls (next b) l)
  | .liftBind (.inr q) next,l => .liftBind (.inr q) (fun z =>
      recordCalls (next z) (if (route q.1).isNone then q.2::l else l))

theorem nextLog {U : Type} (h : ROM.Params) (O : Fin k × Word → StateT U PMF Word)
    (q : Fin (k+1) × Word) (s : State × U) (z : Word × State × U)
    (hz : z∈(host (ROM.hash h true) O q s).support) :
    z.2.1.publicLog=if (route q.1).isNone then q.2::s.1.publicLog else s.1.publicLog := by
  unfold host at hz
  cases eq : route q.1 with
  | none =>
    simp only [eq] at hz
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    simpa [eq] using hash_logged h _ _ _ ht
  | some j =>
    simp only [eq] at hz
    obtain ⟨t,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    simp [eq]

theorem recorded {U α : Type} (h : ROM.Params) (O : Fin k × Word → StateT U PMF Word)
    (C : Client k α) (s : State × U) :
    let H := host (ROM.hash h true) O
    ProbOracleComp.runWith H (recordCalls C s.1.publicLog) s =
      (ProbOracleComp.runWith H C s).map (fun r => ((r.1,r.2.1.publicLog),r.2)) := by
  intro H
  induction C generalizing s with
  | pure a => simp [recordCalls,ProbOracleComp.runWith_pure]
  | liftBind q next ih =>
    cases q with
    | inl b =>
      change ((ProbComp.unifOracle b).map (fun z => (z,s))).bind _ =
        (((ProbComp.unifOracle b).map (fun z => (z,s))).bind _).map _
      simp only [PMF.bind_map,PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun z => ih z s)
    | inr q =>
      change (H q s).bind _=((H q s).bind _).map _
      rw [PMF.map_bind]
      apply Probability.PMF.bind_congr_on_support
      intro z hz
      have l := nextLog h O q s z hz
      dsimp only
      rw [←l]
      exact ih z.1 z.2
end Foundations.DHROMInteractiveLog
