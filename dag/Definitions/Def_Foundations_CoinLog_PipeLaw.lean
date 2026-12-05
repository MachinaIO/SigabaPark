import Definitions.Def_Foundations_CoinLog_PipeMachine

/-!
# The two-pass pipeline machine: its output law

`run_pipeM`: the pipeline machine `pipeM N stop T` (`Def_Foundations_CoinLog_PipeMachine`) outputs
`encodeTuple [o₁, o₂]`, where `o₁` is the output of pass 1 (`T` steps of `CoinLog.logPTM N stop`
from the start) and `o₂` that of pass 2 (`T` steps of `CoinLog.replPTM N` from the start of `N`
with pass 1's log): `run_pipeM_twoPassC` states it with `CoinLog.twoPassC`.

The steps: the support facts of pass 1 (`pass1_support`, from `CoinLog.eval_logPTM` and
`coins_local`: heads within `T` cells, tapes blank from `T` on, the log `tapeOfList L` with
`|L| ≤ T`); the reset (`runs_eTM`) leaves `N`'s tapes blank with shifted heads, so pass 2 runs on a
translate of its start configuration (`Compose.law_shift`); the emission (`runs_jTM`).
-/

namespace Foundations
namespace Pipe

open SigabaNeo SigabaNeo.Compose SigabaNeo.Compose.DigitPrep Cslib Turing MultiTapeMachine

variable {k n : ℕ} {x : List Bool}

variable (N : MultiTapePTM k Bool (Fin n)) (stop : Fin n → Bool) (T : ℕ)

/-! ### Pass 1: support -/

theorem toF0_initialConfig_log :
    (c1 N x) = cf0 ((CoinLog.logPTM N stop).initialConfig x) := by
  rw [CoinLog.initialConfig_logPTM]; rfl

/-- **Support facts of pass 1.** -/
theorem pass1_support (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x)
    (hf : f ∈ (law (toF0 (CoinLog.logPTM N stop)) T (c1 N x)).support) :
    ∃ L : List Bool, L.length ≤ T ∧ f.tapes.workTapes (Fin.last k) = tapeOfList L ∧
      f.tapes.workTapePos (Fin.last k) = L.length ∧ f.tapes.inputPos.val ≤ T + 1 ∧
      (∀ i : Fin k, |f.tapes.workTapePos i.castSucc| ≤ T) ∧
      (∀ (i : Fin k) (z : ℤ), (T : ℤ) ≤ |z| → f.tapes.workTapes i.castSucc z = none) ∧
      f.tapes.output.length ≤ T := by
  have hout := Compose.length_output_of_mem_law _ _ _ _ hf
  simp only [c1_output, List.length_nil, zero_add] at hout
  rw [c1, law_toF0, CoinLog.eval_logPTM, PMF.map_comp, PMF.mem_support_map_iff] at hf
  obtain ⟨cs, hcs, rfl⟩ := hf
  have hlen := BitString.length_of_mem_support_uniformList hcs
  set cfg := N.initialConfig x
  set L := (CoinLog.logRun N stop cs cfg true).1 with hLdef
  have hpre : L = cs.take L.length := CoinLog.logRun_prefix N stop cs cfg true
  have hLT : L.length ≤ T := by
    have := congrArg List.length hpre
    rw [List.length_take] at this
    omega
  obtain ⟨g1, g2, g3⟩ := coins_local N cs cfg
  rw [hlen] at g1 g2 g3
  refine ⟨L, hLT, by simp [cf0, CoinLog.config, hLdef], by simp [cf0, CoinLog.config, hLdef], ?_,
    fun i => ?_,
    fun i z hz => ?_, by simpa using hout⟩
  · simp [cf0, CoinLog.config, cfg, MultiTapeMachine.initialConfig] at g1 ⊢; omega
  · have := g2 i
    simpa [cf0, CoinLog.config, cfg, MultiTapeMachine.initialConfig] using this
  · have := g3 i z (by simpa [cfg, MultiTapeMachine.initialConfig] using hz)
    simpa [cf0, CoinLog.config, cfg, MultiTapeMachine.initialConfig] using this

/-! ### The end of pass 1 -/

theorem aF_w (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) (l : Fin (k + 5)) :
    (aF T f).tapes.workTapes l =
      if h : l.val ≤ k then f.tapes.workTapes ⟨l.val, by omega⟩
      else if l.val = k + 3 then tapeOfList f.tapes.output
      else if l.val = k + 1 then clkTape T
      else if l.val = k + 2 then flagTape else fun _ => none := by
  rw [aF, embed_eOf_w]
  split_ifs with h1 h2 h3 h4
  · exact aux_w_lo _ _ _ _ h1 _
  · exact aux_w_out _ _ _ _
  · exact aux_w_clk _ _ _ _
  · rw [dE_w, if_neg (by omega), if_pos h4]
  · rw [dE_w, if_neg (by omega), if_neg (by omega)]

theorem aF_p (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) (l : Fin (k + 5)) :
    (aF T f).tapes.workTapePos l =
      if h : l.val ≤ k then f.tapes.workTapePos ⟨l.val, by omega⟩
      else if l.val = k + 3 then (f.tapes.output.length : ℤ)
      else if l.val = k + 1 then 1 else 0 := by
  rw [aF, embed_eOf_p]
  split_ifs with h1 h2 h3
  · exact aux_p_lo _ _ _ _ h1 _
  · exact aux_p_out _ _ _ _
  · rw [aux_p_clk]; ring
  · rw [dE_p, if_neg h3]

@[simp] theorem aF_output (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) :
    (aF T f).tapes.output = [] := rfl

@[simp] theorem aF_inputPos (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) :
    (aF T f).tapes.inputPos = f.tapes.inputPos := rfl

/-! ### The reset -/

/-- The handoff into the reset. -/
theorem start_eTM {S : Type} (c : Config (k + 5) Bool S (Fin 0) x) :
    Sequential.start (eTM k) c =
      ec c.tapes.workTapes c.tapes.workTapePos (some 0) c.tapes.inputPos
        (fun i => c.tapes.workTapes ⟨i.val, by omega⟩)
        (fun i => c.tapes.workTapePos ⟨i.val, by omega⟩)
        (c.tapes.workTapePos (iL k)) (c.tapes.workTapePos (iC k)) c.tapes.output := by
  refine Config.ext (Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl)
    (funext fun o => o.elim0)
  · simp only [ec, bc, eF, Sequential.start, Cfg.withState]
    split_ifs <;> rfl
  · simp only [ec, bc, eP, Sequential.start, Cfg.withState]
    split_ifs with h1 h2 h3
    · rfl
    · congr 1; exact Fin.ext h2
    · congr 1; exact Fin.ext h3
    · rfl

/-- The heads of `N` before the reset. -/
def NPf (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) : Fin k → ℤ :=
  fun i => f.tapes.workTapePos i.castSucc

/-- The end of the reset. -/
def eFin (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x) :
    Config (k + 5) Bool (Fin 13) (Fin 0) x :=
  ec (aF T f).tapes.workTapes (aF T f).tapes.workTapePos none ⟨1, by omega⟩
    (fun _ _ => none) (fun i => NPf f i + (3 * T + 5)) 0 (1 - T) []

/-- **The reset after pass 1.** -/
theorem runs_reset (f : Config (k + 1) Bool (Fin n × Bool) (Fin 0) x)
    (hf : f ∈ (law (toF0 (CoinLog.logPTM N stop)) T (c1 N x)).support) :
    ∃ t, t ≤ tEB T ∧ Runs (eTM k) (Sequential.start (eTM k) (aF T f)) t (eFin T f) := by
  obtain ⟨L, hLT, hLw, hLp, hip, hpos, hblank, -⟩ := pass1_support N stop T f hf
  have hL : (aF T f).tapes.workTapes (iL k) = tapeOfList L := by
    rw [aF_w, dif_pos (by simp [iL])]; exact hLw
  have hC : (aF T f).tapes.workTapes (iC k) = clkTape T := by
    rw [aF_w, dif_neg (by simp [iC]), if_neg (by simp [iC]), if_pos (by simp [iC])]
  have hlp : (aF T f).tapes.workTapePos (iL k) = L.length := by
    rw [aF_p, dif_pos (by simp [iL])]; exact hLp
  have hcp : (aF T f).tapes.workTapePos (iC k) = 1 := by
    rw [aF_p, dif_neg (by simp [iC]), if_neg (by simp [iC]), if_pos (by simp [iC])]
  obtain ⟨t, ht, hr⟩ := runs_eTM (aF T f).tapes.workTapes (aF T f).tapes.workTapePos [] T L hL hC
    f.tapes.inputPos (fun i => (aF T f).tapes.workTapes ⟨i.val, by omega⟩)
    (fun i => (aF T f).tapes.workTapePos ⟨i.val, by omega⟩)
  refine ⟨t, by unfold tEB; omega, ?_⟩
  rw [start_eTM, hlp, hcp]
  have hNF : ∀ i : Fin k, (aF T f).tapes.workTapes ⟨i.val, by omega⟩ = f.tapes.workTapes i.castSucc :=
    fun i => by rw [aF_w, dif_pos (show i.val ≤ k by omega)]; rfl
  have hNP : ∀ i : Fin k, (aF T f).tapes.workTapePos ⟨i.val, by omega⟩ = NPf f i :=
    fun i => by rw [aF_p, dif_pos (show i.val ≤ k by omega)]; rfl
  have e1 : ER T (fun i : Fin k => (aF T f).tapes.workTapes ⟨i.val, by omega⟩)
      (fun i : Fin k => (aF T f).tapes.workTapePos ⟨i.val, by omega⟩ - (2 * T + 5)) 5 =
      fun _ _ => none := by
    funext i
    simp only [ER, hNF, hNP]
    have h1 := hpos i
    rw [abs_le] at h1
    have h2 : NPf f i - (2 * T + 5) ≤ -(T : ℤ) := by unfold NPf; omega
    have h3 : (T : ℤ) ≤ NPf f i - (2 * T + 5) + ((5 * (T + 2) : ℕ) : ℤ) := by
      unfold NPf; push_cast; omega
    exact eraseIv_blank _ _ _ T (fun z hz => hblank i z hz) h2 h3
  have e2 : EPs T (fun i : Fin k => (aF T f).tapes.workTapePos ⟨i.val, by omega⟩ - (2 * T + 5)) 5 =
      fun i => NPf f i + (3 * T + 5) := by
    funext i
    simp only [EPs, hNP]
    push_cast; ring
  rw [e1, e2] at hr
  exact hr

end Pipe
end Foundations
