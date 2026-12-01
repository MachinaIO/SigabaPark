import Definitions.Def_Foundations_SigncryptionGateTape

/-! # Native admission port for protected authenticated encryption
A rejected query leaves the external AE state intact. A forwarded query
uses the external state exactly once, and its reply updates the admission flag. -/
namespace Foundations.SigncryptionGatePort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM
open SigncryptionGateTape
variable {n : ℕ}
def budget (Q L : ℕ) := 2*Q+2*L+3
noncomputable def port (j : Fin n) (always select : Bool) (Q L : ℕ) :=
  SigChallengeIDOptionalQuery.routine j (prep always Q L) (post select) Q L (budget Q L)
noncomputable def step {U : Type} (O : Fin n × Word → StateT U PMF Word) (j : Fin n)
    (always select : Bool) (L : ℕ) (q : Word) (s : Bool × U) : PMF (Word × Bool × U) :=
  if always || s.1 then (O (j,q) s.2).map fun z => (z.1.take L,admit select s.1 (z.1.take L),z.2)
  else PMF.pure ([],s)

theorem runs {U : Type} (O : Fin n × Word → StateT U PMF Word) (j : Fin n)
    (always select live : Bool) (Q L : ℕ) (q : Word) (hq : q.length≤Q) :
    Relay.FwdRuns O (port j always select Q L) (Inline.layout q [] (flag live)) (fun u =>
      (step O j always select L q (live,u)).map (fun z => (Inline.layout q z.1 (flag z.2.1),z.2.2))) := by
  let v := Inline.layout (m:=21) q [] (flag live)
  let w := ready always live q L
  have fl (b : Bool) : (flag b).length≤1 := by cases b <;> decide
  have fit : Fits v (fun _ => budget Q L) := by
    intro t
    have small := fl live
    simp only [v,Inline.layout];split_ifs <;> simp [budget] <;> omega
  have mw : Fits w (fun _ => budget Q L) := by
    intro t
    by_cases e : t=19
    · subst t;simp [w,ready,budget];have := fl (always || live);omega
    by_cases e' : t=21
    · subst t;simp [w,ready,budget,MultiTapeTM.length_frame];omega
    simpa [w,ready,Function.update_of_ne e,Function.update_of_ne e',v] using fit t
  have prepLaw := prepared always live Q L q hq
  change (prep always Q L).run v=w at prepLaw
  have en : w 19≠[] → SigChallengeIDOptionalQuery.Enabled w q Q L := fun _ => ⟨rfl,hq,rfl,rfl⟩
  have fitr (r : Word) (hr : r.length≤L) : Fits (Function.update w (SigChallengeIDOptionalQuery.pins MRoutine.tOut) r) (fun _ => budget Q L) := by
    intro t;by_cases e : t=SigChallengeIDOptionalQuery.pins MRoutine.tOut
    · simp [e,budget];omega
    · simpa [Function.update_of_ne e] using mw t
  have hp := shape always select Q L
  have comp := SigChallengeIDOptionalQuery.runs O j _ _ Q L (budget Q L) v q hp.1 hp.2 fit
    (prepLaw ▸ mw) (prepLaw ▸ en) (prepLaw ▸ fitr)
  dsimp only at comp
  rw [prepLaw] at comp
  convert comp using 1 <;> try rfl
  funext u
  have clr : Function.update w 20 ([]:Word)=w := by
    exact Function.update_eq_self 20 w
  have end0 := returned always live select q [] L
  change (post select).run (Function.update w 20 [])=_ at end0
  rw [clr] at end0
  rw [show SigChallengeIDOptionalQuery.pins MRoutine.tOut=(20:Fin 24) from rfl]
  by_cases yes : (always || live)=true
  · have armed : w 19≠[] := by simp [w,ready,flag,yes]
    simp only [step,yes,if_true,if_neg armed,PMF.map_comp,Function.comp_def]
    apply congrArg (fun f => (O (j,q) u).map f)
    funext r
    rw [show w=ready always live q L from rfl,returned]
  · simp [step,yes,w,ready,flag,PMF.pure_map] at *
    simpa [admit,flag] using congrArg (fun st => PMF.pure (st,u)) end0.symm
end Foundations.SigncryptionGatePort
