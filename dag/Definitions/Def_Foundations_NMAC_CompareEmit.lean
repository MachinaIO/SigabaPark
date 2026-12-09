import Definitions.Def_Foundations_NMAC_ComparePhase
import SigabaNeoStd.Machines.Prog.Machine

/-! # Comparing two host replies and emitting the collision bit -/
namespace Foundations.NMAC.ComparePhase
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeMachine MultiTapeTM Foundations.MRoutine

def result {n : ℕ} (s : Store n) (i j o : Fin n) :=
  Function.update s o [decide (s i = s j)]

noncomputable def compareEmit {n : ℕ} (i j o : Fin n) : MultiTapePTM n Bool (CQ (eqSpec i j o).e ⊕ Bool) (Fin 1) :=
  (MultiTapePTM.ofDeterministic (colTM (eqSpec i j o))).seq
    (MultiTapePTM.ofDeterministic (emitTM o))

theorem runs_emit {n : ℕ} (o : Fin n) (x out : List Bool) (s : Store n) :
    (MultiTapePTM.ofDeterministic (emitTM o) : MultiTapePTM n Bool Bool (Fin 1)).RunsWords x s out
      (2*(s o).length+2) (pure ()) (fun _ => s) (fun _ => s o) := by
  intro τ O u cfg htapes hbuf
  change cfg.tapes = wordsCfg x (some (emitTM o).q₀) s out at htapes
  dsimp only
  rw [MultiTapePTM.run_interpret_runOracleConfigFrom_ofDeterministic, htapes,
    emitTM_runFrom]
  simp only [ProbOracleComp.runWith_pure, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff,
    forall_eq, true_and]
  exact hbuf

theorem runs_compareEmit {n : ℕ} (i j o : Fin n) (B : ℕ) (s : Store n)
    (hB : maxLen s ≤ B) (x out : List Bool) :
    (compareEmit i j o).RunsWords x s out (2*(B+1)+3+4) (pure ()) (fun _ => result s i j o)
      (fun _ => [decide (s i = s j)]) := by
  let t := result s i j o
  have h := colTM_runsWords (Operation := Fin 1) (eqSpec i j o) x s t out
    (t := 2*(B+1)+3) (by change 2*(maxLen s+0)+3 ≤ _; omega) (eq_result i j o s)
  have h1 : (MultiTapePTM.ofDeterministic (colTM (eqSpec i j o)) : MultiTapePTM n Bool _ (Fin 1)).RunsWords
      x s out (2*(B+1)+3) (pure ()) (fun _ => t) (fun _ => []) := by
    intro τ O u cfg ht hb
    obtain ⟨law,clean⟩ := h τ O u cfg ht hb
    refine ⟨?_,clean⟩
    rw [law]
    simp
  have hv : t o = [decide (s i = s j)] := Function.update_self ..
  have h2 := runs_emit o x (out ++ []) t
  rw [hv] at h2
  exact h1.seq_pure_left h2

noncomputable def driver {n : ℕ} (e f : Fin 3 ↪ Fin n) (o : Fin n) :=
  (calls e f).seq (compareEmit (e tOut) (f tOut) o)

theorem runs_driver {n : ℕ} (e f : Fin 3 ↪ Fin n) (apart : ∀ j, f j ≠ e tOut)
    (o : Fin n) (q r : List Bool) (lim B D : ℕ) (hq : q.length ≤ B) (hr : r.length ≤ B)
    (s : Store n) (hD : maxLen s ≤ D) (hl : lim ≤ D)
    (he : s (e tIn) = request q lim) (hf : s (f tIn) = request r lim)
    (he0 : s (e tOut) = []) (he2 : s (e 2) = [])
    (hf0 : s (f tOut) = []) (hf2 : s (f 2) = []) (x out : List Bool) :
    (driver e f o).RunsWords x s out (queryTime B lim + queryTime B lim + (2*(D+1)+3+4))
      (replies q r lim) (fun ab => result (stored s e f ab) (e tOut) (f tOut) o)
      (fun ab => [decide (ab.1 = ab.2)]) := by
  have h := runs_calls e f apart q r lim B hq hr s he hf he0 he2 hf0 hf2 x out
  have hi (ab : List Bool × List Bool) : stored s e f ab (e tOut) = ab.1 := by
    simp [stored,(apart tOut).symm]
  have hj (ab : List Bool × List Bool) : stored s e f ab (f tOut) = ab.2 := by simp [stored]
  apply MultiTapePTM.RunsWords.seq_pure_right (emit₂ := fun ab => [decide (ab.1 = ab.2)]) _ h
  · intro ab τ O u v hab
    rw [law_replies] at hab
    obtain ⟨a,_,ha⟩ := (PMF.mem_support_bind_iff ..).mp hab
    obtain ⟨b,_,hpair⟩ := (PMF.mem_support_map_iff ..).mp ha
    have heq := congrArg Prod.fst hpair
    change (a.1.take lim,b.1.take lim) = ab at heq
    subst ab
    have hb := maxLen_update_le s (e tOut) (a.1.take lim) hD ((List.length_take_le ..).trans hl)
    have hc := maxLen_update_le _ (f tOut) (b.1.take lim) hb ((List.length_take_le ..).trans hl)
    simpa only [hi,hj] using runs_compareEmit (e tOut) (f tOut) o D (stored s e f (a.1.take lim,b.1.take lim)) hc x (out ++ [])
  · intro a b hab
    have hst := congrArg Prod.fst hab
    apply Prod.ext
    · simpa only [hi] using congrFun hst (e tOut)
    · simpa only [hj] using congrFun hst (f tOut)

end Foundations.NMAC.ComparePhase
