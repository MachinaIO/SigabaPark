import Definitions.Def_Foundations_CoinLog_PipeEmit

/-!
# The two-pass pipeline machine: phases and handoffs

For a closed fair-coin machine `N` (`k` tapes, states `Fin n`), a stopping predicate `stop` and a
clock `T`, `pipePTM N stop T` runs on `k + 5` tapes (`N`'s tapes, the coin log `k`, the unary
clock `k + 1`, the junk flag `k + 2` of the clock preparation, the output buffers `k + 3`, `k + 4`)
in five phases (`MultiTapePTM.seq`):

1. `PP`: the digit-counter clock preparation `DigitPrep.dprepTM k T` (on `N`'s tapes and the log as
   tracks): the clock `clkTape T`, head at `1 - T`;
2. `AA`: pass 1, `CoinLog.logPTM N stop` with its output on tape `k + 3`, under the clock
   (`2 T + 1` steps);
3. `eTM k`: the parallel reset (`Def_Foundations_CoinLog_PipeErase`);
4. `BB`: pass 2, `CoinLog.replPTM N` with its output on tape `k + 4`, under the clock;
5. `jTM k`: the output `encodeTuple [o₁, o₂]` (`Def_Foundations_CoinLog_PipeEmit`).

This file has the definitions, the configurations at the handoffs, and the support facts of
pass 1 (`pass1_support`).
-/

namespace Foundations
namespace Pipe

open SigabaNeo SigabaNeo.Compose SigabaNeo.Compose.DigitPrep Cslib Turing MultiTapeMachine

variable {k n : ℕ} {x : List Bool}

/-! ### Embeddings of the passes -/

/-- The tapes of a pass: `N`'s tapes and the log, the output buffer `oi`, the clock. -/
def eOfF (k oi : ℕ) (h2 : oi < k + 5) (j : Fin (k + 3)) : Fin (k + 5) :=
  if j.val ≤ k then ⟨j.val, by omega⟩ else if j.val = k + 1 then ⟨oi, h2⟩ else ⟨k + 1, by omega⟩

theorem eOfF_val (k oi : ℕ) (h2 : oi < k + 5) (j : Fin (k + 3)) :
    (eOfF k oi h2 j).val = if j.val ≤ k then j.val else if j.val = k + 1 then oi else k + 1 := by
  unfold eOfF; split_ifs <;> rfl

/-- The embedding of a pass. -/
def eOf (k oi : ℕ) (h1 : k + 2 ≤ oi) (h2 : oi < k + 5) : Fin (k + 3) ↪ Fin (k + 5) :=
  ⟨eOfF k oi h2, by
    intro a b h
    have hv := congrArg Fin.val h
    rw [eOfF_val, eOfF_val] at hv
    have := a.isLt; have := b.isLt
    ext; split_ifs at hv <;> omega⟩

theorem eOf_val (k oi : ℕ) (h1 : k + 2 ≤ oi) (h2 : oi < k + 5) (j : Fin (k + 3)) :
    (eOf k oi h1 h2 j).val = if j.val ≤ k then j.val else if j.val = k + 1 then oi else k + 1 :=
  eOfF_val k oi h2 j

theorem embed_eOf_w {S : Type} (oi : ℕ) (h1 : k + 2 ≤ oi) (h2 : oi < k + 5)
    (c : Config (k + 3) Bool S (Fin 0) x) (X : Fin (k + 5) → ℤ → Option Bool) (P : Fin (k + 5) → ℤ)
    (l : Fin (k + 5)) :
    (c.embed (eOf k oi h1 h2) X P).tapes.workTapes l =
      if h : l.val ≤ k then c.tapes.workTapes ⟨l.val, by omega⟩
      else if l.val = oi then c.tapes.workTapes ⟨k + 1, by omega⟩
      else if l.val = k + 1 then c.tapes.workTapes ⟨k + 2, by omega⟩ else X l := by
  split_ifs with ha hb hc
  · exact embed_workTapes_of _ _ _ _ (Fin.ext (by rw [eOf_val]; simp; omega))
  · exact embed_workTapes_of _ _ _ _ (Fin.ext (by rw [eOf_val]; simp; omega))
  · exact embed_workTapes_of _ _ _ _ (Fin.ext (by rw [eOf_val]; simp; omega))
  · refine embed_workTapes_of_not _ _ _ _ (fun j hj => ?_)
    have hv := congrArg Fin.val hj
    rw [eOf_val] at hv
    have := j.isLt
    split_ifs at hv <;> omega

theorem embed_eOf_p {S : Type} (oi : ℕ) (h1 : k + 2 ≤ oi) (h2 : oi < k + 5)
    (c : Config (k + 3) Bool S (Fin 0) x) (X : Fin (k + 5) → ℤ → Option Bool) (P : Fin (k + 5) → ℤ)
    (l : Fin (k + 5)) :
    (c.embed (eOf k oi h1 h2) X P).tapes.workTapePos l =
      if h : l.val ≤ k then c.tapes.workTapePos ⟨l.val, by omega⟩
      else if l.val = oi then c.tapes.workTapePos ⟨k + 1, by omega⟩
      else if l.val = k + 1 then c.tapes.workTapePos ⟨k + 2, by omega⟩ else P l := by
  split_ifs with ha hb hc
  · exact embed_workTapePos_of _ _ _ _ (Fin.ext (by rw [eOf_val]; simp; omega))
  · exact embed_workTapePos_of _ _ _ _ (Fin.ext (by rw [eOf_val]; simp; omega))
  · exact embed_workTapePos_of _ _ _ _ (Fin.ext (by rw [eOf_val]; simp; omega))
  · refine embed_workTapePos_of_not _ _ _ _ (fun j hj => ?_)
    have hv := congrArg Fin.val hj
    rw [eOf_val] at hv
    have := j.isLt
    split_ifs at hv <;> omega

/-! ### The machine -/

/-- The clock preparation. -/
def PP (k T : ℕ) : MultiTapePTM (k + 5) Bool (DState k T) (Fin 0) :=
  (dprepTM k T).extendTapes (Fin.castLEEmb (by omega))

/-- Pass 1. -/
def AA (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) :
    MultiTapePTM (k + 5) Bool (Clock.Control (Fin n × Bool)) (Fin 0) :=
  ((toF0 (CoinLog.logPTM N stop)).outputToTape.withClock).extendTapes
    (eOf k (k + 3) (by omega) (by omega))

/-- Pass 2. -/
def BB (N : MultiTapePTM k Bool (Fin n)) :
    MultiTapePTM (k + 5) Bool (Clock.Control (Fin n)) (Fin 0) :=
  ((toF0 (CoinLog.replPTM N)).outputToTape.withClock).extendTapes
    (eOf k (k + 4) (by omega) (by omega))

/-- The states of the pipeline. -/
abbrev PipeState (k n T : ℕ) : Type :=
  DState k T ⊕ (Clock.Control (Fin n × Bool) ⊕ (Fin 13 ⊕ (Clock.Control (Fin n) ⊕ Fin 8)))

/-- **The pipeline machine.** -/
def pipePTM (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ) :
    MultiTapePTM (k + 5) Bool (PipeState k n T) (Fin 0) :=
  (PP k T).seq ((AA N stop).seq ((eTM k).seq ((BB N).seq (jTM k))))

/-- The step budget of the reset. -/
def tEB (T : ℕ) : ℕ := 9 * T + 21
/-- The step budget of the emission. -/
def tJB (T : ℕ) : ℕ := 6 * T + 6

/-- The clock of the pipeline. -/
noncomputable def pipeTime (k T : ℕ) : ℕ :=
  dprepTime k T + ((2 * T + 1) + (tEB T + ((2 * T + 1) + tJB T)))

/-- **The pipeline as a machine.** -/
noncomputable def pipeM (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ) :
    Machine :=
  Machine.ofPTMOps (pipePTM N stop T) (pipeTime k T)

/-! ### Inner configurations of the passes -/

section Inner

variable {S : Type}

theorem aux_cfg_w (f : Config (k + 1 + 1) Bool S (Fin 0) x) (t : ℤ → Option Bool) (p : ℤ)
    (ph : Bool) : (AuxiliaryTape.config f t p ph).tapes.workTapes =
      (AuxiliaryTape.stopped (Phase := Bool) f t p).tapes.workTapes := rfl

theorem aux_cfg_p (f : Config (k + 1 + 1) Bool S (Fin 0) x) (t : ℤ → Option Bool) (p : ℤ)
    (ph : Bool) : (AuxiliaryTape.config f t p ph).tapes.workTapePos =
      (AuxiliaryTape.stopped (Phase := Bool) f t p).tapes.workTapePos := rfl

theorem aux_w_lo (f : Config (k + 1) Bool S (Fin 0) x) (t : ℤ → Option Bool) (p : ℤ) (j : ℕ)
    (hj : j ≤ k) (h3 : j < k + 1 + 1 + 1) :
    (AuxiliaryTape.stopped (Phase := Bool) (OutputToTape.config f) t p).tapes.workTapes
      ⟨j, h3⟩ = f.tapes.workTapes ⟨j, by omega⟩ := by
  have : (⟨j, h3⟩ : Fin (k + 1 + 1 + 1)) = (Fin.castSucc (Fin.castSucc ⟨j, by omega⟩)) := rfl
  rw [this]
  simp only [AuxiliaryTape.stopped, OutputToTape.config, MultiTapeTM.outCfg, Fin.lastCases_castSucc]

theorem aux_p_lo (f : Config (k + 1) Bool S (Fin 0) x) (t : ℤ → Option Bool) (p : ℤ) (j : ℕ)
    (hj : j ≤ k) (h3 : j < k + 1 + 1 + 1) :
    (AuxiliaryTape.stopped (Phase := Bool) (OutputToTape.config f) t p).tapes.workTapePos
      ⟨j, h3⟩ = f.tapes.workTapePos ⟨j, by omega⟩ := by
  have : (⟨j, h3⟩ : Fin (k + 1 + 1 + 1)) = (Fin.castSucc (Fin.castSucc ⟨j, by omega⟩)) := rfl
  rw [this]
  simp only [AuxiliaryTape.stopped, OutputToTape.config, MultiTapeTM.outCfg, Fin.lastCases_castSucc]

theorem aux_w_out (f : Config (k + 1) Bool S (Fin 0) x) (t : ℤ → Option Bool) (p : ℤ)
    (h3 : k + 1 < k + 1 + 1 + 1) :
    (AuxiliaryTape.stopped (Phase := Bool) (OutputToTape.config f) t p).tapes.workTapes
      ⟨k + 1, h3⟩ = tapeOfList f.tapes.output := by
  have : (⟨k + 1, h3⟩ : Fin (k + 1 + 1 + 1)) = Fin.castSucc (Fin.last (k + 1)) := rfl
  rw [this]
  simp only [AuxiliaryTape.stopped, OutputToTape.config, MultiTapeTM.outCfg, Fin.lastCases_castSucc,
    Fin.lastCases_last]

theorem aux_p_out (f : Config (k + 1) Bool S (Fin 0) x) (t : ℤ → Option Bool) (p : ℤ)
    (h3 : k + 1 < k + 1 + 1 + 1) :
    (AuxiliaryTape.stopped (Phase := Bool) (OutputToTape.config f) t p).tapes.workTapePos
      ⟨k + 1, h3⟩ = f.tapes.output.length := by
  have : (⟨k + 1, h3⟩ : Fin (k + 1 + 1 + 1)) = Fin.castSucc (Fin.last (k + 1)) := rfl
  rw [this]
  simp only [AuxiliaryTape.stopped, OutputToTape.config, MultiTapeTM.outCfg, Fin.lastCases_castSucc,
    Fin.lastCases_last]

theorem aux_w_clk (f : Config (k + 1) Bool S (Fin 0) x) (t : ℤ → Option Bool) (p : ℤ)
    (h3 : k + 2 < k + 1 + 1 + 1) :
    (AuxiliaryTape.stopped (Phase := Bool) (OutputToTape.config f) t p).tapes.workTapes
      ⟨k + 2, h3⟩ = t := by
  have : (⟨k + 2, h3⟩ : Fin (k + 1 + 1 + 1)) = Fin.last (k + 1 + 1) := rfl
  rw [this]
  simp only [AuxiliaryTape.stopped, Fin.lastCases_last]

theorem aux_p_clk (f : Config (k + 1) Bool S (Fin 0) x) (t : ℤ → Option Bool) (p : ℤ)
    (h3 : k + 2 < k + 1 + 1 + 1) :
    (AuxiliaryTape.stopped (Phase := Bool) (OutputToTape.config f) t p).tapes.workTapePos
      ⟨k + 2, h3⟩ = p := by
  have : (⟨k + 2, h3⟩ : Fin (k + 1 + 1 + 1)) = Fin.last (k + 1 + 1) := rfl
  rw [this]
  simp only [AuxiliaryTape.stopped, Fin.lastCases_last]

/-- The three cases of an inner tape index. -/
theorem inner_cases (j : Fin (k + 1 + 1 + 1)) :
    (j.val ≤ k ∧ j = ⟨j.val, by omega⟩) ∨ j = ⟨k + 1, by omega⟩ ∨ j = ⟨k + 2, by omega⟩ := by
  have := j.isLt
  by_cases h : j.val ≤ k
  · exact Or.inl ⟨h, rfl⟩
  · by_cases h' : j.val = k + 1
    · exact Or.inr (Or.inl (Fin.ext h'))
    · exact Or.inr (Or.inr (Fin.ext (by simp; omega)))

end Inner

/-! ### After the preparation -/

/-- The end of the preparation. -/
def dE (k T : ℕ) (x : List Bool) : Config (k + 5) Bool (DState k T) (Fin 0) x :=
  (dFin (x := x) k T T).embed (Fin.castLEEmb (by omega)) (fun _ _ => none) (fun _ => 0)

theorem dE_w (T : ℕ) (l : Fin (k + 5)) :
    (dE k T x).tapes.workTapes l =
      if l.val = k + 1 then clkTape T else if l.val = k + 2 then flagTape else fun _ => none := by
  by_cases hl : l.val < k + 3
  · rw [dE, embed_workTapes_of (dFin (x := x) k T T) (Fin.castLEEmb (by omega)) _ _
      (j := ⟨l.val, hl⟩) (l := l) (Fin.ext rfl)]
    simp only [dFin, gc, dF]
    split_ifs <;> first | rfl | omega | (funext z; cases z <;> rfl)
  · rw [dE, embed_workTapes_of_not _ _ _ _ (fun j hj => by
      have hv := congrArg Fin.val hj
      have h1 : ((Fin.castLEEmb (show k + 3 ≤ k + 5 by omega)) j).val = j.val := rfl
      have := j.isLt; omega)]
    rw [if_neg (by omega), if_neg (by omega)]

theorem dE_p (T : ℕ) (l : Fin (k + 5)) :
    (dE k T x).tapes.workTapePos l = if l.val = k + 1 then 1 - (T : ℤ) else 0 := by
  by_cases hl : l.val < k + 3
  · rw [dE, embed_workTapePos_of (dFin (x := x) k T T) (Fin.castLEEmb (by omega)) _ _
      (j := ⟨l.val, hl⟩) (l := l) (Fin.ext rfl)]
    simp only [dFin, gc, dP]
    split_ifs <;> first | rfl | omega
  · rw [dE, embed_workTapePos_of_not _ _ _ _ (fun j hj => by
      have hv := congrArg Fin.val hj
      have h1 : ((Fin.castLEEmb (show k + 3 ≤ k + 5 by omega)) j).val = j.val := rfl
      have := j.isLt; omega)]
    rw [if_neg (by omega)]

/-! ### Pass 1 -/

variable (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ)

/-- The first configuration of pass 1, inside the clock and the output redirection. -/
def c1 (x : List Bool) : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x :=
  cf0 (CoinLog.config (N.initialConfig x) true (tapeOfList []) 0)

/-- The start of pass 1. -/
def a0 (x : List Bool) : Config (k + 5) Bool (Clock.Control (Fin n × Bool)) (Fin 0) x :=
  (AuxiliaryTape.config (OutputToTape.config (c1 N x)) (clkTape T) (1 - T) false).embed
    (eOf k (k + 3) (by omega) (by omega)) (dE k T x).tapes.workTapes (dE k T x).tapes.workTapePos

theorem tapeOfList_nil' : tapeOfList ([] : List Bool) = fun _ => none := by
  funext p; cases p <;> rfl

theorem c1_w (i : Fin (k + 1)) : (c1 N x).tapes.workTapes i = fun _ => none := by
  induction i using Fin.lastCases with
  | last => simp [c1, cf0, CoinLog.config, tapeOfList_nil']
  | cast i => simp [c1, cf0, CoinLog.config, MultiTapeMachine.initialConfig]

theorem c1_p (i : Fin (k + 1)) : (c1 N x).tapes.workTapePos i = 0 := by
  induction i using Fin.lastCases with
  | last => simp [c1, cf0, CoinLog.config]
  | cast i => simp [c1, cf0, CoinLog.config, MultiTapeMachine.initialConfig]

@[simp] theorem c1_output : (c1 N x).tapes.output = [] := rfl

theorem start_AA : Sequential.start (AA N stop) (dE k T x) = a0 N T x := by
  refine embed_eq _ _ _ rfl rfl rfl (fun j => ?_) (fun j => ?_)
  · simp only [Sequential.start_workTapes]
    rw [dE_w, eOf_val, aux_cfg_w]
    rcases inner_cases j with ⟨h1, hj⟩ | hj | hj
    · rw [hj, aux_w_lo _ _ _ _ h1, c1_w]; simp only; rw [if_pos h1, if_neg (by omega),
        if_neg (by omega)]
    · rw [hj, aux_w_out]; simp [tapeOfList_nil']
    · rw [hj, aux_w_clk]; simp
  · simp only [Sequential.start_workTapePos]
    rw [dE_p, eOf_val, aux_cfg_p]
    rcases inner_cases j with ⟨h1, hj⟩ | hj | hj
    · rw [hj, aux_p_lo _ _ _ _ h1, c1_p]; simp only; rw [if_pos h1, if_neg (by omega)]
    · rw [hj, aux_p_out]; simp
    · rw [hj, aux_p_clk]; simp

/-- The end of pass 1, from a final configuration `f` of `logPTM`. -/
def aF (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) :
    Config (k + 5) Bool (Clock.Control (Fin n × Bool)) (Fin 0) x :=
  (AuxiliaryTape.stopped (OutputToTape.config f) (clkTape T) (1 - T + T)).embed
    (eOf k (k + 3) (by omega) (by omega)) (dE k T x).tapes.workTapes (dE k T x).tapes.workTapePos

theorem law_AA : law (AA N stop) (2 * T + 1) (a0 N T x) =
    (law (toF0 (CoinLog.logPTM N stop)) T (c1 N x)).map (aF T) := by
  rw [a0, AA, law_extendTapes, law_withClock _ _ _ _ _ (AndThen.clk_budget T) (AndThen.clk_stop T),
    law_outputToTape, PMF.map_comp, PMF.map_comp]
  rfl

theorem exact_AA : Exact (AA N stop) (a0 N T x) (2 * T + 1) :=
  exact_extendTapes _ _ _ _ _ _
    (exact_withClock _ _ _ _ _ (AndThen.clk_budget T) (AndThen.clk_stop T))

end Pipe
end Foundations
