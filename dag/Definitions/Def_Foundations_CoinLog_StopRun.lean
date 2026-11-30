import Definitions.Def_Foundations_CoinLogPTM

/-!
# The two-pass experiment of a closed machine as one stopped run and two continuations

Support for the rewinding reductions of Boneh–Shoup (v0.6), Lemma 19.2 (p. 758) and the proof of
Theorem 19.1 (p. 759), at machine level. `Def_Foundations_CoinLogPTM` proves `twoPassC_eq`: the
two passes (log, then replay) of a closed fair-coin machine `M` are two continuations, on
independent coins, from the configuration reached on the logged prefix of pass 1's coins. This file
puts that identity in the form of the law-level kit (`RewindKit.twoPass_eq`: one split, then two
independent continuations):

* `stopRun M stop t c`: the law of the configuration at which `M`, started at `c` with `t` steps on
  its clock, first is in a state of `stop` (or has halted, or has used its clock), together with
  the number of steps left on the clock;
* `contLaw M t c`: the law of the configuration after `t` more steps from `c` (fresh fair coins);
* `pairLaw M t c`: two independent continuations from `c`.

**Main result** `twoPassC_eq_stopRun`:
`twoPassC M stop T cfg = (stopRun M stop T cfg).bind fun ct => pairLaw M ct.2 ct.1`.

The proof is by induction on the clock from `twoPassC_eq`: the logged prefix is a stopping time
of the coin sequence. Nothing here is specific to a primitive.
-/

namespace Foundations
namespace CoinLog

open Cslib Turing MultiTapeMachine MultiTapePTM

variable {k : ℕ} {S : Type} {input : List Bool}

/-- **The stopped run**: from `c` with `t` steps on the clock, run `M` on fresh fair coins until
the first state of `stop`, the halt, or the end of the clock; the configuration reached and the
number of steps left. -/
noncomputable def stopRun (M : MultiTapePTM k Bool S) (stop : S → Bool) :
    ℕ → Config k Bool S Empty input → PMF (Config k Bool S Empty input × ℕ)
  | 0, c => PMF.pure (c, 0)
  | t + 1, c =>
    match c.tapes.state with
    | none => PMF.pure (c, t + 1)
    | some q =>
      if stop q then PMF.pure (c, t + 1)
      else (Probability.PMF.uniformOfFintype Bool).bind fun b => stopRun M stop t ((M.withCoin b).step c)

/-- The configuration after `t` steps of `M` from `c`, on fresh fair coins. -/
noncomputable def contLaw (M : MultiTapePTM k Bool S) (t : ℕ) (c : Config k Bool S Empty input) :
    PMF (Config k Bool S Empty input) :=
  (BitString.uniformList t).map fun cs => M.runClosedConfigFromCoins cs c

/-- Two independent continuations of `t` steps from `c`. -/
noncomputable def pairLaw (M : MultiTapePTM k Bool S) (t : ℕ) (c : Config k Bool S Empty input) :
    PMF (Config k Bool S Empty input × Config k Bool S Empty input) :=
  (contLaw M t c).bind fun y => (contLaw M t c).map fun y' => (y, y')

theorem contLaw_eq_eval (M : MultiTapePTM k Bool S) (t : ℕ) (c : Config k Bool S Empty input) :
    contLaw M t c = ProbComp.eval (M.runClosedConfigFrom t c) :=
  (eval_runClosedConfigFrom_eq_map_coins M t c).symm

/-- Once logging is off, nothing more is logged. -/
theorem logRun_false (M : MultiTapePTM k Bool S) (stop : S → Bool) :
    ∀ (cs : List Bool) (cfg : Config k Bool S Empty input), (logRun M stop cs cfg false).1 = [] := by
  intro cs
  induction cs with
  | nil => intro cfg; simp [logRun]
  | cons b cs ih =>
    intro cfg
    cases hq : cfg.tapes.state with
    | none => simp [logRun, hq]
    | some q => simp [logRun, hq, ih]

/-- The right-hand side of `twoPassC_eq`, as a function of the clock and the start. -/
noncomputable def twoPassE (M : MultiTapePTM k Bool S) (stop : S → Bool) (T : ℕ)
    (cfg : Config k Bool S Empty input) :
    PMF (Config k Bool S Empty input × Config k Bool S Empty input) :=
  (BitString.uniformList T).bind fun cs =>
    (BitString.uniformList (T - (logRun M stop cs cfg true).1.length)).map fun cs' =>
      (M.runClosedConfigFromCoins (cs.drop (logRun M stop cs cfg true).1.length)
          (M.runClosedConfigFromCoins (logRun M stop cs cfg true).1 cfg),
        M.runClosedConfigFromCoins cs'
          (M.runClosedConfigFromCoins (logRun M stop cs cfg true).1 cfg))

theorem pairLaw_eq (M : MultiTapePTM k Bool S) (t : ℕ) (c : Config k Bool S Empty input) :
    pairLaw M t c = (BitString.uniformList t).bind fun cs =>
      (BitString.uniformList t).map fun cs' =>
        (M.runClosedConfigFromCoins cs c, M.runClosedConfigFromCoins cs' c) := by
  rw [pairLaw, contLaw, PMF.bind_map]
  congr 1; funext cs
  simp only [Function.comp_apply, PMF.map_comp]
  rfl

/-- If nothing is ever logged from `cfg`, `twoPassE` is two continuations from `cfg`. -/
theorem twoPassE_of_nolog (M : MultiTapePTM k Bool S) (stop : S → Bool) (T : ℕ)
    (cfg : Config k Bool S Empty input)
    (h : ∀ cs : List Bool, (logRun M stop cs cfg true).1 = []) :
    twoPassE M stop T cfg = pairLaw M T cfg := by
  rw [twoPassE, pairLaw_eq]
  congr 1; funext cs
  rw [h cs]
  simp only [List.length_nil, List.drop_zero, Nat.sub_zero]
  rfl

theorem logRun_cons_live (M : MultiTapePTM k Bool S) (stop : S → Bool) (b : Bool)
    (cs : List Bool) (cfg : Config k Bool S Empty input) (q : S) (hq : cfg.tapes.state = some q)
    (hs : stop q = false) :
    (logRun M stop (b :: cs) cfg true).1 = b :: (logRun M stop cs ((M.withCoin b).step cfg) true).1 := by
  simp [logRun, hq, hs]

theorem twoPassE_succ_live (M : MultiTapePTM k Bool S) (stop : S → Bool) (T : ℕ)
    (cfg : Config k Bool S Empty input) (q : S) (hq : cfg.tapes.state = some q)
    (hs : stop q = false) :
    twoPassE M stop (T + 1) cfg =
      (Probability.PMF.uniformOfFintype Bool).bind fun b => twoPassE M stop T ((M.withCoin b).step cfg) := by
  rw [twoPassE, BitString.uniformList_succ, PMF.bind_bind]
  congr 1; funext b
  rw [PMF.bind_map, twoPassE]
  congr 1; funext cs
  simp only [Function.comp_apply]
  rw [logRun_cons_live M stop b cs cfg q hq hs]
  simp only [List.length_cons, List.drop_succ_cons, Nat.add_sub_add_right]
  rfl

theorem twoPassE_eq (M : MultiTapePTM k Bool S) (stop : S → Bool) :
    ∀ (T : ℕ) (cfg : Config k Bool S Empty input),
      twoPassE M stop T cfg = (stopRun M stop T cfg).bind fun ct => pairLaw M ct.2 ct.1 := by
  intro T
  induction T with
  | zero =>
    intro cfg
    rw [stopRun, PMF.pure_bind, pairLaw_eq, twoPassE]
    simp [logRun]; rfl
  | succ T ih =>
    intro cfg
    cases hq : cfg.tapes.state with
    | none =>
      have hst : stopRun M stop (T + 1) cfg = PMF.pure (cfg, T + 1) := by
        simp only [stopRun, hq]
      rw [hst, PMF.pure_bind]
      exact twoPassE_of_nolog M stop _ cfg fun cs => by
        rcases cs with _ | ⟨b, cs⟩
        · rfl
        · simp [logRun, hq]
    | some q =>
      cases hs : stop q
      · have hst : stopRun M stop (T + 1) cfg = (Probability.PMF.uniformOfFintype Bool).bind fun b =>
            stopRun M stop T ((M.withCoin b).step cfg) := by
          simp only [stopRun, hq, hs, Bool.false_eq_true, ite_false]
        rw [hst, PMF.bind_bind, twoPassE_succ_live M stop T cfg q hq hs]
        congr 1; funext b
        exact ih _
      · have hst : stopRun M stop (T + 1) cfg = PMF.pure (cfg, T + 1) := by
          simp only [stopRun, hq, hs, ite_true]
        rw [hst, PMF.pure_bind]
        exact twoPassE_of_nolog M stop _ cfg fun cs => by
          rcases cs with _ | ⟨b, cs⟩
          · rfl
          · simp [logRun, hq, hs, logRun_false]

/-- **The two-pass experiment is one stopped run and two independent continuations**: pass 1 and
pass 2 of `twoPassC` continue, on independent fresh coins and with the clock left, from the
configuration at which `M` first is in a state of `stop`. -/
theorem twoPassC_eq_stopRun (M : MultiTapePTM k Bool S) (stop : S → Bool) (T : ℕ)
    (cfg : Config k Bool S Empty input) :
    twoPassC M stop T cfg = (stopRun M stop T cfg).bind fun ct => pairLaw M ct.2 ct.1 := by
  rw [twoPassC_eq]
  exact twoPassE_eq M stop T cfg

end CoinLog
end Foundations
