import Definitions.Def_Foundations_CoinLog_PipeLaw

/-!
# The two-pass pipeline machine: pass 2, the emission, and the output law

* `start_BB`: after the reset, pass 2 starts on a **translate** (`Compose.shiftCfg`) of its start
  configuration `c2` (the start of `N` with pass 1's log tape): the tapes of `N` are blank and
  their heads are shifted by `p_i + 3 T + 5`.
* `law_BB`: pass 2 under its clock, and `Compose.law_shift` brings it back to `c2`.
* **`run_pipeM`**: the output law of `pipeM N stop T`: pass 1 for `T` steps, pass 2 for `T`
  steps from `c2`, output `encodeTuple [o₁, o₂]`.
-/

namespace Foundations
namespace Pipe

open SigabaNeo SigabaNeo.Compose SigabaNeo.Compose.DigitPrep Cslib Turing MultiTapeMachine

variable {k n : ℕ} {x : List Bool}

variable (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ)

/-- The start configuration of pass 2: the start of `N` with pass 1's log tape `f`. -/
def c2 (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) : Config (k + 1) Bool (Fin n) (Fin 0) x :=
  cf0 (CoinLog.configR (N.initialConfig x) (f.tapes.workTapes (Fin.last k)) 0)

/-- The translation of pass 2. -/
def dF2 (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) : Fin (k + 1) → ℤ :=
  fun i => if i.val < k then f.tapes.workTapePos i + (3 * T + 5) else 0

theorem c2_w (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) (i : Fin (k + 1)) :
    (c2 N f).tapes.workTapes i =
      if i.val < k then fun _ => none else f.tapes.workTapes (Fin.last k) := by
  induction i using Fin.lastCases with
  | last => simp [c2, cf0, CoinLog.configR]
  | cast i => simp [c2, cf0, CoinLog.configR, MultiTapeMachine.initialConfig]

theorem c2_p (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) (i : Fin (k + 1)) :
    (c2 N f).tapes.workTapePos i = 0 := by
  induction i using Fin.lastCases with
  | last => simp [c2, cf0, CoinLog.configR]
  | cast i => simp [c2, cf0, CoinLog.configR, MultiTapeMachine.initialConfig]

@[simp] theorem c2_output (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) :
    (c2 N f).tapes.output = [] := rfl

/-- The start of pass 2. -/
def b0 (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) :
    Config (k + 5) Bool (Clock.Control (Fin n)) (Fin 0) x :=
  (AuxiliaryTape.config (OutputToTape.config (shiftCfg (dF2 T f) (c2 N f))) (clkTape T) (1 - T)
    false).embed (eOf k (k + 4) (by omega) (by omega)) (eFin T f).tapes.workTapes
    (eFin T f).tapes.workTapePos

theorem eFin_w (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) (l : Fin (k + 5)) :
    (eFin T f).tapes.workTapes l = if l.val < k then fun _ => none else (aF T f).tapes.workTapes l := by
  simp only [eFin, ec, bc, eF]
  split_ifs <;> rfl

theorem eFin_p (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) (l : Fin (k + 5)) :
    (eFin T f).tapes.workTapePos l =
      if h : l.val < k then NPf f ⟨l.val, h⟩ + (3 * T + 5) else if l.val = k then 0
      else if l.val = k + 1 then 1 - T else (aF T f).tapes.workTapePos l := by
  simp only [eFin, ec, bc, eP]

theorem eOf_lo (oi : ℕ) (h1 : k + 2 ≤ oi) (h2 : oi < k + 5) (j : ℕ) (hj : j ≤ k)
    (h3 : j < k + 3) : eOf k oi h1 h2 ⟨j, h3⟩ = ⟨j, by omega⟩ :=
  Fin.ext (by rw [eOf_val]; simp [hj])

theorem eOf_out (oi : ℕ) (h1 : k + 2 ≤ oi) (h2 : oi < k + 5) (h3 : k + 1 < k + 3) :
    eOf k oi h1 h2 ⟨k + 1, h3⟩ = ⟨oi, h2⟩ :=
  Fin.ext (by rw [eOf_val]; simp)

theorem eOf_clk (oi : ℕ) (h1 : k + 2 ≤ oi) (h2 : oi < k + 5) (h3 : k + 2 < k + 3) :
    eOf k oi h1 h2 ⟨k + 2, h3⟩ = ⟨k + 1, by omega⟩ :=
  Fin.ext (by rw [eOf_val]; simp)

theorem start_BB (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) :
    Sequential.start (BB N) (eFin T f) = b0 N T f := by
  refine embed_eq _ _ _ rfl (Fin.ext ?_) rfl (fun j => ?_) (fun j => ?_)
  · show (1 : ℕ) = ((1 : Fin (x.length + 2)) : ℕ)
    rw [Fin.val_one]
  · simp only [Sequential.start_workTapes]
    rw [aux_cfg_w]
    rcases j with ⟨jv, hjv⟩
    by_cases h1 : jv ≤ k
    · rw [eOf_lo _ _ _ _ h1, aux_w_lo _ _ _ _ h1, shiftCfg_workTapes, c2_w, eFin_w]
      simp only [Fin.val_mk]
      by_cases h2 : jv < k
      · rw [if_pos h2, if_pos h2]
      · rw [if_neg h2, if_neg h2, aF_w, dif_pos (show jv ≤ k by omega)]
        have hk : jv = k := by omega
        subst hk
        funext p
        simp only [dF2, Fin.val_mk, lt_irrefl, if_false, sub_zero]
        rfl
    · by_cases h2 : jv = k + 1
      · subst h2
        rw [eOf_out, aux_w_out, eFin_w, aF_w]
        simp [shiftCfg, OutputToTape.config, MultiTapeTM.outCfg, tapeOfList_nil']
      · obtain rfl : jv = k + 2 := by omega
        rw [eOf_clk, aux_w_clk, eFin_w, aF_w]
        simp
  · simp only [Sequential.start_workTapePos]
    rw [aux_cfg_p]
    rcases j with ⟨jv, hjv⟩
    by_cases h1 : jv ≤ k
    · rw [eOf_lo _ _ _ _ h1, aux_p_lo _ _ _ _ h1, shiftCfg_workTapePos, c2_p, eFin_p]
      simp only [Fin.val_mk]
      by_cases h2 : jv < k
      · rw [dif_pos h2]
        simp [dF2, h2, NPf]
      · rw [dif_neg h2, if_pos (by omega)]
        simp [dF2, h2]
    · by_cases h2 : jv = k + 1
      · subst h2
        rw [eOf_out, aux_p_out, eFin_p, aF_p]
        simp [shiftCfg, OutputToTape.config, MultiTapeTM.outCfg]
      · obtain rfl : jv = k + 2 := by omega
        rw [eOf_clk, aux_p_clk, eFin_p]
        simp

/-- The end of pass 2, from a final configuration `g` of `replPTM`. -/
def bF (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) (g : Config (k + 1) Bool (Fin n) (Fin 0) x) :
    Config (k + 5) Bool (Clock.Control (Fin n)) (Fin 0) x :=
  (AuxiliaryTape.stopped (OutputToTape.config g) (clkTape T) (1 - T + T)).embed
    (eOf k (k + 4) (by omega) (by omega)) (eFin T f).tapes.workTapes (eFin T f).tapes.workTapePos

theorem law_BB (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) :
    law (BB N) (2 * T + 1) (b0 N T f) =
      (law (toF0 (CoinLog.replPTM N)) T (c2 N f)).map (fun g => bF T f (shiftCfg (dF2 T f) g)) := by
  rw [b0, BB, law_extendTapes, law_withClock _ _ _ _ _ (AndThen.clk_budget T) (AndThen.clk_stop T),
    law_outputToTape, law_shift, PMF.map_comp, PMF.map_comp, PMF.map_comp]
  rfl

theorem exact_BB (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) :
    Exact (BB N) (b0 N T f) (2 * T + 1) :=
  exact_extendTapes _ _ _ _ _ _
    (exact_withClock _ _ _ _ _ (AndThen.clk_budget T) (AndThen.clk_stop T))

/-! ### The emission -/

theorem start_jTM {S : Type} (c : Config (k + 5) Bool S (Fin 0) x) :
    Sequential.start (jTM k) c =
      bc (some 0) c.tapes.inputPos c.tapes.workTapes c.tapes.workTapePos c.tapes.output :=
  Config.ext rfl (funext fun o => o.elim0)

theorem runs_emit (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x)
    (g : Config (k + 1) Bool (Fin n) (Fin 0) x) :
    ∃ t, t ≤ 3 * f.tapes.output.length + 3 * g.tapes.output.length + 6 ∧
      Runs (jTM k) (Sequential.start (jTM k) (bF T f g)) t
        (bc none (bF T f g).tapes.inputPos (bF T f g).tapes.workTapes (bF T f g).tapes.workTapePos
          (encodeTuple [f.tapes.output, g.tapes.output])) := by
  rw [start_jTM]
  have h1 : (bF T f g).tapes.workTapes (idx k false) = tapeOfList f.tapes.output := by
    rw [bF, embed_eOf_w]
    simp only [idx, Bool.false_eq_true, if_false, Fin.val_mk]
    rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), eFin_w, if_neg (by simp),
      aF_w, dif_neg (by simp), if_pos (by simp)]
  have hp1 : (bF T f g).tapes.workTapePos (idx k false) = f.tapes.output.length := by
    rw [bF, embed_eOf_p]
    simp only [idx, Bool.false_eq_true, if_false, Fin.val_mk]
    rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), eFin_p, dif_neg (by simp),
      if_neg (by simp), if_neg (by simp), aF_p, dif_neg (by simp), if_pos (by simp)]
  have h2 : (bF T f g).tapes.workTapes (idx k true) = tapeOfList g.tapes.output := by
    rw [bF, embed_eOf_w]
    simp only [idx, if_true, Fin.val_mk]
    rw [dif_neg (by omega)]
    exact aux_w_out _ _ _ _
  have hp2 : (bF T f g).tapes.workTapePos (idx k true) = g.tapes.output.length := by
    rw [bF, embed_eOf_p]
    simp only [idx, if_true, Fin.val_mk]
    rw [dif_neg (by omega)]
    exact aux_p_out _ _ _ _
  exact runs_jTM _ _ _ _ _ h1 h2 hp1 hp2

end Pipe
end Foundations
