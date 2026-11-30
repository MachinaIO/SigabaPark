import Definitions.Def_Foundations_CramerShoup_RedTrackedStep

/-! # Coupling the concrete replay and witness log to the collision recorder -/
namespace Foundations.CSM.RecorderStep
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode SeedTrace CramerShoup
variable (C : Comp)

def trace (l : Log) := (hist l,l.1)
noncomputable def O (b : Bool) (p : Seed) := LogOracle.oracle C false true b p
noncomputable def recorder (b : Bool) (p : Seed) :=
  WitnessRun.recorder C p.r p.β p.γ b p.k (LocalDecrypt.localLaw C false p.α p.β p.γ p.r)

theorem step (b : Bool) (t : ℕ) (p : Seed) (v : Valid C false t p) (q : Fin 2 × Word) (l : Log)
    (hl : SeedTrace.Fits C l) :
    ((O C b p) q l).map (fun z => (z.1,trace z.2)) = recorder C b p q (trace l) := by
  rcases q with ⟨op,q⟩
  have h := LogOracle.game_step C false true b t p v (op,q) l hl
  simp only [recorder,WitnessRun.recorder,trace]
  simp only [tag,LogOracle.forget] at h
  rw [← h]; simp only [PMF.map_comp,Function.comp_def,LogOracle.forget,CramerShoup.proj,trace]
  have upd := WitnessClip.update_take C p.r p.β p.γ op q l.1
  by_cases he : op = PKE.encOp
  · simp [O,LogOracle.oracle,he,LogOracle.enc,PMF.map_comp,Function.comp_def,WitnessRun.update]
  · simp only [WitnessRun.update,he,ite_false] at upd
    simp [O,LogOracle.oracle,he,LogOracle.hit,PMF.map_comp,Function.comp_def,WitnessRun.update,
      LogOracle.clip,WitnessRun.target] at upd ⊢
    exact congrArg (fun w => (LogOracle.decLaw C false p l (q.take (inspectCap C+1))).map
      (fun a => (a,hist (w,l.2),w))) upd

theorem run (b : Bool) (t : ℕ) (p : Seed) (v : Valid C false t p) (A : Machine 2) :
    (A.runWith (O C b p) (view C p) ([],[])).map (fun z => (z.1,trace z.2)) =
      A.runWith (recorder C b p) (view C p) ([],[]) :=
  ProbOracleComp.runWith_map_state_of_invariant _ _ trace (SeedTrace.Fits C)
    (LogOracle.preserve C false true b t p v) (step C b t p v)
    (A.machine.runOracle A.time (view C p)) ([],[]) (SeedTrace.empty C)

end Foundations.CSM.RecorderStep
