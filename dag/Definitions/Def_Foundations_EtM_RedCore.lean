import Definitions.Def_Foundations_MachineRoutine
import Definitions.Def_Foundations_InlineForward
import Definitions.Def_Foundations_ElGamal_Fetch
import Definitions.Def_Foundations_EtM_Machines
import SigabaNeoStd.Machines.Prog.CoinLoop

/-!
# The common layout of the EtM reductions' handler routines

Shared infrastructure for the forwarding handlers of the two reductions of Theorem 9.2
(Boneh–Shoup v0.6, Section 9.4.1): `B_cpa` (`Def_Foundations_EtM_CPARed`) and `B_mac`
(`Def_Foundations_EtM_CIRed`). Each handler routine runs on `nT Mc = 45 + mTapes Mc` tapes (the
inlining kit's layout: query `0`, answer `1`, handler state `2`), where `Mc` is the one machine the
handler runs (`S` for `B_cpa`, `E` for `B_mac`):

* a **view** of `42` tapes (`eW`: view tape `1` is the answer, `2` the state, the others scratch),
  on which closed tape programs `P : Prog 42` act (`viewPhase P`, `srunsView`), using the
  `Prog 42` toolbox of `Def_Foundations_ElGamal_Machines` / `Def_Foundations_EtM_Machines`;
* the machine block (`eB`): the phase `machPhase Mc` reads view tape `40` and writes view tape `41`;
* the prefix phase (`eT`): view tape `39` receives the first `L + 1` bits of the query;
* the query phase (`eQ`): view tape `36` holds `frame q ++ 1^lim`, view tape `37` receives the
  answer.

Every store of the routines is `G q v`: the query `q` on tape `0`, the view `v`, all other tapes
blank (`layout_G`, `update_G`, `embedF_G`). The fetch channel's routine (`fetchP`) draws the key
at its first query (`coinsAt`) and answers the fixed word `w₀` (`law_fetchP`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.EtMR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG

/-! ### The tapes -/

section Tapes

variable (Mc : Machine)

/-- The number of tapes of the routines. -/
abbrev nT : ℕ := 42 + mTapes Mc + 3

/-- The position of view tape `i`. -/
def eWf (i : Fin 42) : Fin (nT Mc) :=
  if i.val = 1 then ⟨1, by unfold nT; omega⟩ else if i.val = 2 then ⟨2, by unfold nT; omega⟩
  else ⟨i.val + 3, by unfold nT; omega⟩

theorem eWf_val (i : Fin 42) :
    (eWf Mc i).val = if i.val = 1 then 1 else if i.val = 2 then 2 else i.val + 3 := by
  unfold eWf
  split_ifs <;> rfl

theorem eWf_inj : Function.Injective (eWf Mc) := by
  intro a b h
  have h' := congrArg Fin.val h
  rw [eWf_val, eWf_val] at h'
  apply Fin.ext
  split_ifs at h' <;> omega

/-- **The view.** -/
def eW : Fin 42 ↪ Fin (nT Mc) := ⟨eWf Mc, eWf_inj Mc⟩

theorem eW_val (i : Fin 42) :
    (eW Mc i).val = if i.val = 1 then 1 else if i.val = 2 then 2 else i.val + 3 := by
  exact eWf_val Mc i

theorem eW_ne_zero (i : Fin 42) : eW Mc i ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [eW_val] at this
  simp at this
  split_ifs at this <;> omega

theorem eW_val_lt (i : Fin 42) : (eW Mc i).val < 45 := by
  rw [eW_val]
  split_ifs <;> omega

/-- The position of tape `j` of the machine block. -/
def eBf (j : Fin (mTapes Mc)) : Fin (nT Mc) :=
  if j = inW Mc then eW Mc 40 else if j = outW Mc then eW Mc 41 else ⟨45 + j.val, by unfold nT; omega⟩

theorem eBf_val (j : Fin (mTapes Mc)) : (eBf Mc j).val =
    if j = inW Mc then 43 else if j = outW Mc then 44 else 45 + j.val := by
  unfold eBf
  split_ifs <;> simp [eW_val]

theorem eBf_inj : Function.Injective (eBf Mc) := by
  intro a b h
  have h' := congrArg Fin.val h
  rw [eBf_val, eBf_val] at h'
  have hio := inW_ne_outW Mc
  split_ifs at h' <;>
    first | omega | (subst_vars; rfl) | exact Fin.ext (by omega)

/-- **The machine block.** -/
def eB : Fin (mTapes Mc) ↪ Fin (nT Mc) := ⟨eBf Mc, eBf_inj Mc⟩

theorem eB_inW : eB Mc (inW Mc) = eW Mc 40 := by
  show eBf Mc (inW Mc) = _
  unfold eBf; rw [if_pos rfl]

theorem eB_outW : eB Mc (outW Mc) = eW Mc 41 := by
  show eBf Mc (outW Mc) = _
  unfold eBf; rw [if_neg (inW_ne_outW Mc).symm, if_pos rfl]

theorem eB_other (j : Fin (mTapes Mc)) (h1 : j ≠ inW Mc) (h2 : j ≠ outW Mc) :
    (eB Mc j).val = 45 + j.val := by
  show (eBf Mc j).val = _
  rw [eBf_val, if_neg h1, if_neg h2]

/-- The prefix phase: output view `39`, input the query tape, mark view `38`. -/
def eT : Fin 3 ↪ Fin (nT Mc) :=
  ⟨![eW Mc 39, 0, eW Mc 38], by
    intro a b h
    have h39 : (eW Mc 39).val = 42 := by rw [eW_val]; rfl
    have h38 : (eW Mc 38).val = 41 := by rw [eW_val]; rfl
    fin_cases a <;> fin_cases b <;> simp [Fin.ext_iff, h39, h38] at h ⊢⟩

/-- The query phase: output view `37`, input view `36`, mark view `35`. -/
def eQ : Fin 3 ↪ Fin (nT Mc) :=
  ⟨![eW Mc 37, eW Mc 36, eW Mc 35], by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> exact absurd ((eW Mc).injective h) (by decide)⟩

end Tapes

/-! ### Stores given by a query and a view -/

section Stores

variable (Mc : Machine)

/-- The store with the query `q` and the view `v`, every other tape blank. -/
def G (q : List Bool) (v : Fin 42 → List Bool) : Fin (nT Mc) → List Bool :=
  Function.update (embedF (eW Mc) (fun _ => []) v) 0 q

variable {Mc}

@[simp] theorem G_eW (q : List Bool) (v : Fin 42 → List Bool) (i : Fin 42) :
    G Mc q v (eW Mc i) = v i := by
  simp [G, Function.update_of_ne (eW_ne_zero Mc i)]

@[simp] theorem G_zero (q : List Bool) (v : Fin 42 → List Bool) : G Mc q v 0 = q := by simp [G]

theorem G_other (q : List Bool) (v : Fin 42 → List Bool) (j : Fin (nT Mc)) (h0 : j ≠ 0)
    (h : ∀ i, eW Mc i ≠ j) : G Mc q v j = [] := by
  rw [G, Function.update_of_ne h0]
  rcases embedF_cases (eW Mc) (fun _ => ([] : List Bool)) v j with ⟨_, h'⟩ | ⟨i, hi, _⟩
  · exact h'
  · exact absurd hi (h i)

theorem G_big (q : List Bool) (v : Fin 42 → List Bool) (j : Fin (nT Mc)) (hj : 45 ≤ j.val) :
    G Mc q v j = [] :=
  G_other q v j (by intro h; subst h; simp at hj) (fun i hi => by
    have := eW_val_lt Mc i; rw [hi] at this; omega)

theorem G_comp (q : List Bool) (v : Fin 42 → List Bool) : (fun i => G Mc q v (eW Mc i)) = v := by
  funext i; simp

theorem update_G (q : List Bool) (v : Fin 42 → List Bool) (i : Fin 42) (x : List Bool) :
    Function.update (G Mc q v) (eW Mc i) x = G Mc q (Function.update v i x) := by
  funext j
  by_cases hj : j = eW Mc i
  · subst hj; simp
  · rw [Function.update_of_ne hj]
    by_cases h0 : j = 0
    · subst h0; simp
    · by_cases hr : ∃ i', eW Mc i' = j
      · obtain ⟨i', rfl⟩ := hr
        have : i' ≠ i := fun h => hj (by rw [h])
        simp [Function.update_of_ne this]
      · simp only [not_exists] at hr
        rw [G_other _ _ _ h0 hr, G_other _ _ _ h0 hr]

theorem embedF_G (q : List Bool) (v w : Fin 42 → List Bool) :
    embedF (eW Mc) (G Mc q v) w = G Mc q w := by
  funext j
  rcases embedF_cases (eW Mc) (G Mc q v) w j with ⟨hn, h'⟩ | ⟨i, rfl, h'⟩
  · rw [h']
    by_cases h0 : j = 0
    · subst h0; simp
    · have hr : ∀ i, eW Mc i ≠ j := fun i hi => by
        rw [← hi, MultiTapeTM.partialInv_embed] at hn; simp at hn
      rw [G_other _ _ _ h0 hr, G_other _ _ _ h0 hr]
  · rw [h']; simp

/-- The view of the inlining kit's layout: the answer on view `1`, the state on view `2`. -/
def lv (a w : List Bool) : Fin 42 → List Bool := fun i => if i = 1 then a else if i = 2 then w else []

theorem layout_G (q a w : List Bool) : Inline.layout (m := 42 + mTapes Mc) q a w = G Mc q (lv a w) := by
  funext j
  by_cases h0 : j = 0
  · subst h0; simp [Inline.layout]
  · by_cases hr : ∃ i, eW Mc i = j
    · obtain ⟨i, rfl⟩ := hr
      simp only [G_eW, lv, Inline.layout]
      have hv := eW_val Mc i
      by_cases h1 : i = 1
      · subst h1; simp [Fin.ext_iff, hv]
      · by_cases h2 : i = 2
        · subst h2; simp [Fin.ext_iff, hv]
        · have h1' : i.val ≠ 1 := fun h => h1 (Fin.ext h)
          have h2' : i.val ≠ 2 := fun h => h2 (Fin.ext h)
          have hv' : (eW Mc i).val = i.val + 3 := by rw [hv, if_neg h1', if_neg h2']
          simp only [hv', show i.val + 3 ≠ 0 by omega, show i.val + 3 ≠ 1 by omega,
            show i.val + 3 ≠ 2 by omega, if_false, h1, h2]
    · simp only [not_exists] at hr
      rw [G_other _ _ _ h0 hr]
      have h1 : j.val ≠ 1 := fun h => hr 1 (Fin.ext (by rw [eW_val, h]; rfl))
      have h2 : j.val ≠ 2 := fun h => hr 2 (Fin.ext (by rw [eW_val, h]; rfl))
      have h0' : j.val ≠ 0 := fun h => h0 (Fin.ext h)
      simp [Inline.layout, h0', h1, h2]

end Stores

/-! ### Phases on the stores -/

section Phases

variable (Mc : Machine)

/-- **A closed program on the view.** -/
noncomputable def viewPhase (P : Prog 42) : MultiTapePTM (nT Mc) Bool P.State :=
  (Prog.compile P).extendTapes (eW Mc)

theorem srunsView (P : Prog 42) (hp : P.WF) (ℓ : Fin 42 → ℕ) :
    SRuns (Op := Empty) (viewPhase Mc P) (Prog.timeBoundT P ℓ)
      (fun s => Fits (fun i => s (eW Mc i)) ℓ)
      (fun s => ProbOracleComp.sample
        ((embedF (eW Mc) s) <$> Prog.denote P (fun i => s (eW Mc i)))) := by
  intro s hs
  have h := MultiTapePTM.RunsWords.extendTapes (ws₀ := s) (eW Mc)
    (Prog.compile_runsWordsT P hp [] ℓ _ [] hs)
  show (viewPhase Mc P).RunsWords [] s [] _ (ProbOracleComp.sample
    ((embedF (eW Mc) s) <$> Prog.denote P (fun i => s (eW Mc i)))) id _
  rw [ProbOracleComp.sample_map]
  exact h.of_map _ id (fun _ => [])

/-- The law of a coin-free program. -/
theorem law_cf (P : Prog 42) (hp : P.CoinFree) (v : Store 42) :
    Prog.law P v = PMF.pure (Prog.run P v) := by
  rw [Prog.law, denote_eq_run_of_coinFree P hp, ProbComp.eval_pure]

/-- **The law of a view phase on a store `G q v`.** -/
theorem eval_view (P : Prog 42) (q : List Bool) (v : Fin 42 → List Bool) :
    ProbComp.eval ((embedF (eW Mc) (G Mc q v)) <$> Prog.denote P (fun i => G Mc q v (eW Mc i))) =
      (Prog.law P v).map (G Mc q) := by
  rw [ProbComp.eval_map, G_comp]
  congr 1
  funext w
  exact embedF_G q v w

end Phases

/-! ### The fetch channel: draw the key, answer the fixed word -/

section Fetch

/-- **The fetch program** on the view: if the state (view `2`) is blank, it becomes `true :: k` with
`k` the `n` coins drawn (register `3`, template `4`, counter `5`, coin `6`); the answer (view `1`)
is `w₀`. -/
def fetchP (n : ℕ) (w₀ : List Bool) : Prog 42 :=
  .ifBlank 2 (NumberKit.emitW 2 [true] ⨾ NumberKit.emitW 4 (List.replicate n false) ⨾
      coinsAt 3 4 5 6 ⨾ NumberKit.moveN 2 3 n ⨾ .prim (.clear 3) ⨾ .prim (.clear 4))
    (Prog.nop 2) ⨾ NumberKit.emitW 1 w₀

theorem cf_emitW42 (o : Fin 42) : ∀ C : List Bool, (NumberKit.emitW o C).CoinFree
  | [] => rfl
  | b :: C => by
    have := cf_emitW42 o C
    simp only [Prog.CoinFree] at this
    simp [NumberKit.emitW, Prog.CoinFree, Prog.coinFreeB, this]

theorem lfw (p : Prog 42) (hp : p.LoopFree) : p.WF := wf_of_lf p hp

theorem wf_fetchP (n : ℕ) (w₀ : List Bool) : (fetchP n w₀).WF :=
  ⟨⟨⟨lfw _ (DHM.lf_emitW _ _), lfw _ (DHM.lf_emitW _ _), wf_coinsAt 3 4 5 6 (by decide) (by decide),
      lfw _ (lf_moveN _ _ _), trivial, trivial⟩, lfw _ (by simp [Prog.nop, Prog.LoopFree])⟩,
    lfw _ (DHM.lf_emitW _ _)⟩

theorem cf_seq2 {p q : Prog 42} (hp : p.CoinFree) (hq : q.CoinFree) : (p ⨾ q).CoinFree := by
  simp only [Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at hp hq ⊢
  exact ⟨hp, hq⟩

theorem cf_prim' (a : Prim 42) : (Prog.prim a).CoinFree := rfl

/-- The tail of the fetch program after the coins. -/
def fetchRest (n : ℕ) : Prog 42 := NumberKit.moveN 2 3 n ⨾ .prim (.clear 3) ⨾ .prim (.clear 4)

theorem cf_moveN42 (o x : Fin 42) : ∀ n, (NumberKit.moveN o x n).CoinFree
  | 0 => rfl
  | n + 1 => by
    have := cf_moveN42 o x n
    simp only [Prog.CoinFree] at this
    simp [NumberKit.moveN, Prog.CoinFree, Prog.coinFreeB, this]

theorem cf_fetchRest (n : ℕ) : (fetchRest n).CoinFree :=
  cf_seq2 (cf_moveN42 _ _ _) (cf_seq2 (cf_prim' _) (cf_prim' _))

/-- **The law of the fetch program**, from a blank state. -/
theorem law_fetchP_blank (n : ℕ) (w₀ : List Bool) :
    Prog.law (fetchP n w₀) (lv [] []) =
      (uniformWord n).map fun k => lv w₀ (true :: k) := by
  rw [fetchP, Prog.law_seq, Prog.law_ifBlank, if_pos (by simp [lv])]
  rw [Prog.law_seq_pure (law_cf _ (cf_emitW42 _ _) _), Prog.law_seq_pure (law_cf _ (cf_emitW42 _ _) _),
    NumberKit.run_emitW, NumberKit.run_emitW, Prog.law_seq,
    law_coinsAt (by decide) (by decide) (by decide) (by decide) (by decide) _ (by simp [lv])
      (by simp [lv])]
  simp only [Function.update_self, Function.update_of_ne (show (4 : Fin 42) ≠ 2 by decide),
    show lv [] [] 4 = [] by simp [lv], List.nil_append, List.length_replicate, PMF.bind_map,
    PMF.map_bind]
  rw [← PMF.bind_pure_comp, PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro l hl
  have hlen : l.length = n := BitString.length_of_mem_support_uniformList hl
  simp only [Function.comp_apply]
  show (Prog.law (fetchRest n) _).bind _ = _
  rw [law_cf _ (cf_fetchRest n), PMF.pure_bind, law_cf _ (cf_emitW42 _ _)]
  congr 1
  funext i
  simp only [fetchRest, Prog.run_seq, NumberKit.run_moveN (show (2 : Fin 42) ≠ 3 by decide),
    Prog.run_prim, Prim.apply, NumberKit.run_emitW, Function.update_apply, lv]
  simp only [if_true, ite_true]
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega)]
  fin_cases i <;> simp

/-- **The law of the fetch program**, from a drawn key. -/
theorem law_fetchP_some (n : ℕ) (w₀ k : List Bool) :
    Prog.law (fetchP n w₀) (lv [] (true :: k)) = PMF.pure (lv w₀ (true :: k)) := by
  rw [fetchP, Prog.law_seq, Prog.law_ifBlank, if_neg (by simp [lv]), law_cf _ (by rfl),
    PMF.pure_bind, law_cf _ (cf_emitW42 _ _)]
  congr 1
  funext i
  simp only [Prog.run_nop, NumberKit.run_emitW, Function.update_apply, lv]
  fin_cases i <;> simp

end Fetch

end Foundations.EtMR
