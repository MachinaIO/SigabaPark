import Definitions.Def_Foundations_GaloisMaskForgery
import CslibFrontier.Languages.Probabilistic.RandomOracle

/-! Section 9.7. Maintain the nonce-to-tag-mask table for a nonce-respecting
encryption transcript. A repeated query is refused; the final verification
uses the old mask for a used nonce and an independent uniform mask otherwise. -/
namespace Foundations.GaloisNonceTranscript
open SigabaNeo Cslib GaloisCounter GaloisLengths Probability.PMF
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
abbrev Log (F : Type) := List (Nonce × Input × F)
abbrev Query := Nonce × Input
abbrev Candidate (F : Type) := Nonce × Input × F

noncomputable def cache (h : F → Input → F) (k : F) (log : Log F) (n : Nonce) : Option F :=
  (log.lookup n).map fun z => z.2 - h k z.1

noncomputable def check (B : ℕ) (log : Log F) (z : Candidate F) (tag : F) : Bool := by
  classical
  exact decide (blocks z.2.1 ≤ B ∧ tag=z.2.2 ∧
    (log.lookup z.1).elim True (fun old => blocks old.1 ≤ B ∧ old.1 ≠ z.2.1))

noncomputable def tablePlay (h : F → Input → F) (k : F) (f : Nonce → F) (B : ℕ)
    (ask : Log F → PMF Query) (submit : Log F → PMF (Candidate F)) : ℕ → Log F → PMF Bool
  | 0,log => (submit log).map fun z => check B log z (h k z.2.1 + f z.1)
  | q+1,log => (ask log).bind fun z =>
    if (log.lookup z.1).isSome then tablePlay h k f B ask submit q log
    else tablePlay h k f B ask submit q ((z.1,z.2,h k z.2 + f z.1)::log)

noncomputable def transcript (ask : Log F → PMF Query) : ℕ → Log F → PMF (Log F)
  | 0,log => PMF.pure log
  | q+1,log => (ask log).bind fun z =>
    if (log.lookup z.1).isSome then transcript ask q log
    else (uniformOfFintype F).bind fun t => transcript ask q ((z.1,z.2,t)::log)

noncomputable def score (h : F → Input → F) (k : F) (B : ℕ) (log : Log F) (z : Candidate F) :=
  ((cache h k log z.1).elim (uniformOfFintype F) PMF.pure).map fun r =>
    check B log z (h k z.2.1+r)

theorem insert (h : F → Input → F) (k : F) (log : Log F) (n : Nonce) (x : Input) (r : F) :
    cache h k ((n,x,h k x+r)::log)=Function.update (cache h k log) n (some r) := by
  funext j
  by_cases hj : j=n
  · simp [hj,cache,List.lookup_cons]
  · simp [cache,List.lookup_cons,Function.update_of_ne hj,beq_eq_false_iff_ne.mpr hj]

theorem simulate (h : F → Input → F) (k : F) (B : ℕ) (ask : Log F → PMF Query)
    (submit : Log F → PMF (Candidate F)) (q : ℕ) (log : Log F) :
    (RandomOracle.complete (fun _ : Nonce => uniformOfFintype F) (cache h k log)).bind
      (fun f => tablePlay h k f B ask submit q log) =
    (transcript ask q log).bind (fun l => (submit l).bind (score h k B l)) := by
  induction q generalizing log with
  | zero =>
    simp only [tablePlay,transcript,PMF.pure_bind,← PMF.bind_pure_comp,Function.comp_def]
    rw [PMF.bind_comm]
    apply congrArg (PMF.bind _)
    funext z
    have he := pi_map_eval (fun n => (cache h k log n).elim (uniformOfFintype F) PMF.pure) z.1
    unfold score
    rw [← he,PMF.map_comp,← PMF.bind_pure_comp]
    rfl
  | succ q ih =>
    simp only [tablePlay,transcript,PMF.bind_bind]
    rw [PMF.bind_comm]
    apply congrArg (PMF.bind _)
    funext z
    cases hz : log.lookup z.1 with
    | some old => simpa only [hz,Option.isSome_some,ite_true] using ih log
    | none =>
      simp only [hz,Option.isSome_none,Bool.false_eq_true,ite_false,PMF.bind_bind]
      let next := fun (r : F) (f : Nonce → F) =>
        tablePlay h k f B ask submit q ((z.1,z.2,h k z.2+r)::log)
      have he := congrArg (fun μ : PMF (F × (Nonce → F)) => μ.bind (fun p => next p.1 p.2))
        (RandomOracle.answer_complete (fun _ : Nonce => uniformOfFintype F) (cache h k log) z.1)
      have hc : cache h k log z.1 = none := by simp [cache,hz]
      simp only [monad_bind_eq_bind,RandomOracle.answer_of_none (fun _ : Nonce => uniformOfFintype F) (cache h k log) z.1 hc,
        PMF.bind_bind,PMF.bind_map,Function.comp_def] at he
      change (RandomOracle.complete _ (cache h k log)).bind (fun f => next (f z.1) f) = _
      rw [← he]
      conv_rhs => rw [← uniformOfFintype_bind_add_left (h k z.2)]
      apply congrArg (PMF.bind _)
      funext r
      rw [← insert h k log z.1 z.2 r]
      exact ih _

end Foundations.GaloisNonceTranscript
