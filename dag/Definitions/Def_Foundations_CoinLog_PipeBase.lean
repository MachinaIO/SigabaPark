import Definitions.Def_Foundations_CoinLogPTM
import SigabaNeoStd.Machines.Compose.LinCost
import SigabaNeoStd.Machines.Compose.Shift

/-!
# Pipeline kit for the two-pass machine: closed machines as `Fin 0` machines, locality

Support for `Foundations.CoinLog.twoPass_pipeline` (the machine running pass 1 of
`CoinLog.logPTM`, erasing, and pass 2 of `CoinLog.replPTM` on the same tapes):

* `toF0 m`, `cf0 c`: a closed fair-coin machine (`Empty` channels, as in `Def_Foundations_CoinLogPTM`)
  seen as a machine with `Fin 0` channels (the form of the standard library's `Compose.law`);
  `law_toF0`: its configuration law is that of `runClosedConfigFrom`.
* `coins_local`: a fixed-coin run of `t` steps moves the input head by at most `t` cells, each work
  head by at most `t` cells, and leaves every work cell at distance at least `t` from the start of
  its head unchanged.
* `eraseIv`: a tape with an interval erased; `eraseIv_eraseIv`, `eraseIv_blank`.
* `bc`, `bc_step`: configurations with all tapes given as functions, and one step of an
  arbitrary action on them.

Nothing here is specific to a primitive.
-/

namespace Foundations
namespace Pipe

open SigabaNeo SigabaNeo.Compose Cslib Turing MultiTapeMachine

variable {k : ℕ} {S : Type} {x : List Bool}

/-! ### Closed machines with `Fin 0` channels -/

/-- A closed fair-coin machine with the empty channel type replaced by `Fin 0`. -/
def toF0 (m : MultiTapePTM k Bool S) : MultiTapePTM k Bool S (Fin 0) where
  initial := m.initial
  tr q a w _ := fun bit =>
    match m.tr q a w (fun o => o.elim) bit with
    | .step act _ _ => .step act Fin.elim0 Fin.elim0
    | .query o _ => o.elim

/-- A closed configuration with `Fin 0` channels. -/
def cf0 (c : Config k Bool S Empty x) : Config k Bool S (Fin 0) x := ⟨c.tapes, Fin.elim0⟩

@[simp] theorem cf0_tapes (c : Config k Bool S Empty x) : (cf0 c).tapes = c.tapes := rfl

theorem runConfigFrom_toF0 (m : MultiTapePTM k Bool S) (fuel : ℕ) (cfg : Config k Bool S Empty x) :
    (toF0 m).runConfigFrom (ProbComp.uniform Bool) (fun o => o.elim0) fuel (cf0 cfg) =
      cf0 <$> m.runConfigFrom (ProbComp.uniform Bool) (fun o => o.elim) fuel cfg := by
  apply MultiTapeMachine.runConfigFrom_map
  intro cfg
  cases hs : cfg.tapes.state with
  | none =>
    simp [MultiTapeMachine.runConfigFrom, cf0, hs]
  | some state =>
    simp only [MultiTapeMachine.runConfigFrom, cf0, hs, map_bind, bind_map_left]
    congr 1 with bit : 1
    have hans : (fun o : Empty => (o.elim : Option Bool)) = cfg.answerSymbols :=
      funext fun o => o.elim
    simp only [toF0]
    rw [← hans]
    cases h : m.tr state cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols (fun o => o.elim) bit with
    | step action sym move =>
      simp only [map_pure]
      congr 1
      exact Config.ext rfl (funext fun o => o.elim0)
    | query o _ => exact o.elim

/-- **The law of a closed machine as a `Fin 0` machine.** -/
theorem law_toF0 (m : MultiTapePTM k Bool S) (n : ℕ) (c : Config k Bool S Empty x) :
    law (toF0 m) n (cf0 c) = (ProbComp.eval (m.runClosedConfigFrom n c)).map cf0 := by
  unfold law
  rw [show (noQ : Fin 0 → List Bool → ProbComp (List Bool)) = fun o => o.elim0 from rfl,
    runConfigFrom_toF0, ProbComp.eval_map]
  rfl

/-! ### Locality of fixed-coin runs -/

theorem step_local (m : MultiTapeMachine k Bool S Empty Id) (c : Config k Bool S Empty x) :
    (m.step c).tapes.inputPos.val ≤ c.tapes.inputPos.val + 1 ∧
      (∀ i, |(m.step c).tapes.workTapePos i - c.tapes.workTapePos i| ≤ 1) ∧
      ∀ i z, z ≠ c.tapes.workTapePos i → (m.step c).tapes.workTapes i z = c.tapes.workTapes i z := by
  unfold MultiTapeMachine.step
  cases hs : c.tapes.state with
  | none => simp
  | some q =>
    simp only
    cases h : m.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols with
    | query o _ => exact o.elim
    | step a sym mv =>
      simp only
      refine ⟨?_, fun i => ?_, fun i z hz => ?_⟩
      · exact val_moveInputPos_le _ _
      · exact Turing.workTapePos_apply_le a c.tapes i
      · simp only [Config.step, Turing.Action.apply]
        cases (a.workTapes i).1 with
        | none => rfl
        | some s => exact Function.update_of_ne hz _ _

/-- **Locality of a fixed-coin run.** -/
theorem coins_local (M : MultiTapePTM k Bool S) (cs : List Bool) :
    ∀ c : Config k Bool S Empty x,
      (M.runClosedConfigFromCoins cs c).tapes.inputPos.val ≤ c.tapes.inputPos.val + cs.length ∧
      (∀ i, |(M.runClosedConfigFromCoins cs c).tapes.workTapePos i - c.tapes.workTapePos i| ≤
        cs.length) ∧
      ∀ i z, (cs.length : ℤ) ≤ |z - c.tapes.workTapePos i| →
        (M.runClosedConfigFromCoins cs c).tapes.workTapes i z = c.tapes.workTapes i z := by
  induction cs with
  | nil => intro c; simp [MultiTapePTM.runClosedConfigFromCoins]
  | cons b cs ih =>
    intro c
    rw [CoinLog.runClosed_cons]
    obtain ⟨h1, h2, h3⟩ := step_local (M.withCoin b) c
    obtain ⟨g1, g2, g3⟩ := ih ((M.withCoin b).step c)
    simp only [List.length_cons]
    refine ⟨by omega, fun i => ?_, fun i z hz => ?_⟩
    · have := h2 i; have := g2 i
      calc _ = |((M.runClosedConfigFromCoins cs ((M.withCoin b).step c)).tapes.workTapePos i -
              ((M.withCoin b).step c).tapes.workTapePos i) +
            (((M.withCoin b).step c).tapes.workTapePos i - c.tapes.workTapePos i)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by push_cast; linarith
    · have hi := h2 i
      have hz' : (cs.length : ℤ) ≤ |z - ((M.withCoin b).step c).tapes.workTapePos i| := by
        have : |z - c.tapes.workTapePos i| ≤ |z - ((M.withCoin b).step c).tapes.workTapePos i| +
            |((M.withCoin b).step c).tapes.workTapePos i - c.tapes.workTapePos i| := by
          calc _ = |(z - ((M.withCoin b).step c).tapes.workTapePos i) +
                (((M.withCoin b).step c).tapes.workTapePos i - c.tapes.workTapePos i)| := by
                ring_nf
            _ ≤ _ := abs_add_le _ _
        push_cast at hz; linarith
      rw [g3 i z hz']
      refine h3 i z fun he => ?_
      subst he
      simp at hz
      omega

/-! ### Erased intervals -/

/-- The tape `F` with the cells `s, …, s + j - 1` erased. -/
def eraseIv (F : ℤ → Option Bool) (s : ℤ) (j : ℕ) : ℤ → Option Bool :=
  fun z => if s ≤ z ∧ z < s + j then none else F z

@[simp] theorem eraseIv_zero (F : ℤ → Option Bool) (s : ℤ) : eraseIv F s 0 = F := by
  funext z; simp [eraseIv]

theorem eraseIv_succ (F : ℤ → Option Bool) (s : ℤ) (j : ℕ) :
    upd (eraseIv F s j) (s + j) (some none) = eraseIv F s (j + 1) := by
  funext z
  simp only [upd, eraseIv, Function.update_apply]
  by_cases h : z = s + j
  · subst h; simp
  · rw [if_neg h]; push_cast
    by_cases h' : s ≤ z ∧ z < s + j
    · rw [if_pos h', if_pos (by omega)]
    · rw [if_neg h', if_neg (by omega)]

theorem eraseIv_eraseIv (F : ℤ → Option Bool) (s : ℤ) (a b : ℕ) :
    eraseIv (eraseIv F s a) (s + a) b = eraseIv F s (a + b) := by
  funext z
  simp only [eraseIv]
  push_cast
  by_cases h1 : s + a ≤ z ∧ z < s + a + b
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]
    by_cases h2 : s ≤ z ∧ z < s + a
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

/-- An erased interval covering the written part of a tape leaves it blank. -/
theorem eraseIv_blank (F : ℤ → Option Bool) (s : ℤ) (j : ℕ) (T : ℤ)
    (hF : ∀ z, T ≤ |z| → F z = none) (hs : s ≤ -T) (hj : T ≤ s + j) :
    eraseIv F s j = fun _ => none := by
  funext z
  simp only [eraseIv]
  split_ifs with h
  · rfl
  · apply hF
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]; omega
    · rw [abs_of_neg hz]; omega

/-! ### Configurations given by their tapes -/

/-- A configuration with all tapes and heads given as functions. -/
def bc {m : ℕ} (q : Option S) (ip : Fin (x.length + 2)) (F : Fin m → ℤ → Option Bool)
    (P : Fin m → ℤ) (out : List Bool) : Config m Bool S (Fin 0) x :=
  ⟨⟨q, ip, F, P, out⟩, Fin.elim0⟩

@[simp] theorem bc_state {m : ℕ} (q : Option S) (ip : Fin (x.length + 2))
    (F : Fin m → ℤ → Option Bool) (P : Fin m → ℤ) (out : List Bool) :
    (bc q ip F P out).tapes.state = q := rfl

theorem eq_bc {m : ℕ} (c : Config m Bool S (Fin 0) x) :
    c = bc c.tapes.state c.tapes.inputPos c.tapes.workTapes c.tapes.workTapePos c.tapes.output :=
  Config.ext rfl (funext fun o => o.elim0)

theorem bc_step {m : ℕ} (q q' : Option S) (ip : Fin (x.length + 2)) (F : Fin m → ℤ → Option Bool)
    (P : Fin m → ℤ) (out : List Bool) (di : SignType)
    (W : Fin m → Option (Option Bool) × SignType) (o : Option Bool)
    (sym : Fin 0 → Option Bool) (mv : Fin 0 → SignType) :
    (bc q ip F P out).step ⟨di, W, o, q'⟩ sym mv =
      bc q' (moveInputPos ip di) (fun i => upd (F i) (P i) (W i).1) (fun i => P i + (W i).2)
        (out ++ o.toList) := by
  refine Config.ext ?_ (funext fun o => o.elim0)
  refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl
  · rcases h : (W i).1 with _ | s <;> simp [bc, Config.step, Turing.Action.apply, upd, h]
  · simp [bc, Config.step, Turing.Action.apply]

/-- One step of a machine whose transitions ignore the coin. -/
theorem bc_one {m : ℕ} (M : MultiTapePTM m Bool S (Fin 0))
    (f : S → Option Bool → (Fin m → Option Bool) → Turing.Action m Bool S)
    (hM : ∀ q a w o b, M.tr q a w o b = .step (f q a w) Fin.elim0 Fin.elim0) (q : S)
    (ip : Fin (x.length + 2)) (F : Fin m → ℤ → Option Bool) (P : Fin m → ℤ) (out : List Bool) :
    law M 1 (bc (some q) ip F P out) =
      PMF.pure ((bc (some q) ip F P out).step
        (f q (bc (S := S) (some q) ip F P out).tapes.inputSymbol (fun i => F i (P i)))
        Fin.elim0 Fin.elim0) :=
  law_one_det _ _ rfl _ _ _ (fun b => hM _ _ _ _ b)

end Pipe
end Foundations
