import Definitions.Def_Foundations_CramerShoup_RedLocalRoutine

/-! # Returning a framed witness from the reduction's private tape -/
namespace Foundations.CSM.WitnessRead
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR ElGamalM
open QueryPhase
variable (C : CramerShoup.Comp)

def read : Move (nn C) :=
  (Move.copy 30 2).seq ((Move.read 1 30 (by decide) (by decide) (by decide)).seq (Move.clear 30))

theorem output (w tail : List Bool) (hw : w.length < nn C) :
    Prog.run (read C).block.prog (lv [] (MultiTapeTM.frame w ++ tail)) =
      lv w (MultiTapeTM.frame w ++ tail) := by
  rw [(read C).law]
  · funext j
    by_cases h1 : j = 1 <;> by_cases h2 : j = 2 <;> by_cases h30 : j = 30 <;>
      simp_all [read,Move.seq,Move.copy,Move.read,Move.clear,Function.update_apply,lv,peel_frame]
  · simp [read,Move.seq,Move.copy,Move.read,Move.clear,lv,peel_frame,hw]

noncomputable def routine (ops : ℕ) (Mc : Machine) (B : ℕ) :=
  fwdF (view ops Mc (read C).block.prog) (timeBoundT (read C).block.prog (fun _ => B))

theorem runs {ops : ℕ} {S : Type} (O : Fin ops × List Bool → StateT S PMF (List Bool))
    (Mc : Machine) (B : ℕ) (q w tail : List Bool) (hw : w.length < nn C)
    (hB : (MultiTapeTM.frame w ++ tail).length ≤ B) :
    Relay.FwdRuns O (routine C ops Mc B) (Inline.layout q [] (MultiTapeTM.frame w ++ tail))
      (fun u => PMF.pure (Inline.layout q w (MultiTapeTM.frame w ++ tail),u)) := by
  let st := MultiTapeTM.frame w ++ tail
  have h := at_view ops Mc _ (read C).block.loops (read C).block.coins B q (lv [] st) (fits_lv (by simp) hB)
  rw [output C w tail hw] at h
  have sr : SRuns (view ops Mc (read C).block.prog) (timeBoundT (read C).block.prog (fun _ => B))
      (fun s => s = G Mc q (lv [] st)) (fun _ => pure (G Mc q (lv w st))) := by rintro _ rfl; exact h
  simpa only [routine,layout_G,ProbOracleComp.runWith_pure,st] using fwdRuns_of_sruns O _ _ sr _ rfl

end Foundations.CSM.WitnessRead
