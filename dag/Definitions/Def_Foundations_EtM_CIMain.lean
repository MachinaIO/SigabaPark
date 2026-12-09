import Definitions.Def_Foundations_EtM_CIRed

/-!
# The main handler routine of `B_mac` and its specification

The channel-`0` routine `ciMain` of the CI reduction of Theorem 9.2
(`Def_Foundations_EtM_CIRed`) as a composition of phases on stores, and its specification
(`sruns_ciMain`), in the style of `Def_Foundations_EtM_CPAMain`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Foundations.EtMR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM

section CIParams

variable (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig) (mac : Impl MAC.sig)

/-- The encryption machine. -/
abbrev Em : Machine := e.machine Cipher.Alg.enc

/-- The longest tag of the host. -/
def limS : ℕ := (Sm mac).time

/-- The prefix of the query read. -/
def LcE : ℕ := maxL pE.msgLens

/-- The bound of the variable-length words of the programs. -/
def Ni : ℕ := LcE pE + limS mac + pE.keyLen + (Em e).time + (Cipher.paramsWord pE).length + 3

/-- The bound of the view tapes. -/
def ℓi : Fin 42 → ℕ := fun _ => 4 * Ni pE e mac + 8

/-- The query is a message. -/
def okC (q : List Bool) : Bool := decide (q.length ∈ pE.msgLens)

theorem gC_V (ko : Option (List Bool)) (q : List Bool) :
    gC pE.msgLens (encS ko) (q.take (LcE pE + 1)) = (okC pE q && decide (ko ≠ none)) := by
  unfold gC okC
  congr 1
  · by_cases hq : q.length ≤ LcE pE
    · rw [List.take_of_length_le (by omega)]
    · have h1 : (q.take (LcE pE + 1)).length = LcE pE + 1 := by rw [List.length_take]; omega
      rw [h1]
      have n1 : LcE pE + 1 ∉ pE.msgLens := fun h => by have := le_maxL _ h; unfold LcE at this; omega
      have n2 : q.length ∉ pE.msgLens := fun h => by have := le_maxL _ h; unfold LcE at hq; omega
      simp [n1, n2]
  · rcases ko with _ | k <;> simp [encS]

theorem take_eq_of_okC (q : List Bool) (h : okC pE q = true) : q.take (LcE pE + 1) = q := by
  unfold okC at h
  have := le_maxL _ (of_decide_eq_true h)
  exact List.take_of_length_le (by unfold LcE; omega)

/-! ### Views and predicates -/

/-- After the prefix phase. -/
def W1 (ko : Option (List Bool)) (q : List Bool) : Fin 42 → List Bool :=
  Function.update (lv [] (encS ko)) 39 (q.take (LcE pE + 1))

/-- After stage A. -/
def W2 (ko : Option (List Bool)) (q : List Bool) : Fin 42 → List Bool :=
  vC (Cipher.paramsWord pE) pE.msgLens (encS ko) (q.take (LcE pE + 1))

/-- After the machine phase. -/
def W3 (k q w : List Bool) : Fin 42 → List Bool := Function.update (W2 pE (some k) q) 41 w

/-- After stage B. -/
noncomputable def W4 (k w : List Bool) : Fin 42 → List Bool := vB (limS mac) (true :: k) (StreamCipher.dec1 w)

/-- After the query phase. -/
noncomputable def W5 (k w R : List Bool) : Fin 42 → List Bool := Function.update (W4 mac k w) 37 R

def C0 (s : Fin (nT (Em e)) → List Bool) : Prop :=
  ∃ q ko, InvK pE.keyLen ko ∧ s = G (Em e) q (lv [] (encS ko))
def C1 (s : Fin (nT (Em e)) → List Bool) : Prop :=
  ∃ q ko, InvK pE.keyLen ko ∧ s = G (Em e) q (W1 pE ko q)
def CM (s : Fin (nT (Em e)) → List Bool) : Prop :=
  ∃ q k, k.length = pE.keyLen ∧ okC pE q = true ∧ s = G (Em e) q (W2 pE (some k) q)
def C3 (s : Fin (nT (Em e)) → List Bool) : Prop :=
  ∃ q k w, k.length = pE.keyLen ∧ okC pE q = true ∧ w.length ≤ (Em e).time ∧
    s = G (Em e) q (W3 pE k q w)
noncomputable def C4 (s : Fin (nT (Em e)) → List Bool) : Prop :=
  ∃ q k w, k.length = pE.keyLen ∧ okC pE q = true ∧ w.length ≤ (Em e).time ∧
    s = G (Em e) q (W4 mac k w)
noncomputable def C5 (s : Fin (nT (Em e)) → List Bool) : Prop :=
  ∃ q k w R, k.length = pE.keyLen ∧ okC pE q = true ∧ w.length ≤ (Em e).time ∧
    R.length ≤ limS mac ∧ s = G (Em e) q (W5 mac k w R)
def CZ (s : Fin (nT (Em e)) → List Bool) : Prop :=
  ∃ q ko, InvK pE.keyLen ko ∧ (okC pE q && decide (ko ≠ none)) = false ∧
    s = G (Em e) q (W2 pE ko q)

theorem W2_29 (ko : Option (List Bool)) (q : List Bool) :
    W2 pE ko q 29 = EtMM.flagW (okC pE q && decide (ko ≠ none)) := by
  simp [W2, vC, gC_V]

theorem W2_blank (ko : Option (List Bool)) (q : List Bool) (j : Fin 42) (h2 : j ≠ 2) (h29 : j ≠ 29)
    (h40 : j ≠ 40) : W2 pE ko q j = [] := by
  simp [W2, vC, h2, h29, h40]

theorem W2_some_40 (k q : List Bool) (hq : okC pE q = true) :
    W2 pE (some k) q 40 = encodeTuple [Cipher.paramsWord pE, k, q] := by
  have hg := gC_V pE (some k) q
  have ht := take_eq_of_okC pE q hq
  simp only [W2, vC]
  rw [hg, ht]
  simp [hq, encS]

/-! ### The phases -/

noncomputable def cT := takePhase (Op := Fin 1) (LcE pE) (eT (Em e))
noncomputable def cA := liftOps (ops' := 1) (viewPhase (Em e)
  (ciA (Ni pE e mac) (Cipher.paramsWord pE) (lsE pE)))
noncomputable def cM := liftOps (ops' := 1) (machPhase (Em e) (eB (Em e)))
noncomputable def cB := liftOps (ops' := 1) (viewPhase (Em e) (ciB (Ni pE e mac) (limS mac)))
noncomputable def cQ := queryPhase (0 : Fin 1) (eQ (Em e))
noncomputable def cC := liftOps (ops' := 1) (viewPhase (Em e) (ciC (Ni pE e mac)))
noncomputable def cZ := liftOps (ops' := 1) (viewPhase (Em e) (Prog.nop 2))

/-- **The channel-`0` routine of `B_mac`.** -/
noncomputable def ciMain :=
  ((cT pE e).seq (cA pE e mac)).seq (MultiTapePTM.branch (eW (Em e) 29)
    ((((cM e).seq (cB pE e mac)).seq (cQ e)).seq (cC pE e mac)) (cZ e))

theorem Ni_ge : LcE pE + limS mac + pE.keyLen + (Em e).time + (Cipher.paramsWord pE).length + 3 ≤
    Ni pE e mac := le_rfl

theorem srcT : SRuns (cT pE e) (takeTime (LcE pE)) (C0 pE e)
    (fun s => pure (Function.update s (eT (Em e) tOut) ((s (eT (Em e) tIn)).take (LcE pE + 1)))) :=
  (srunsTake (Op := Fin 1) _ _).mono le_rfl fun s ⟨q, ko, _, hs⟩ => by
    subst hs; rw [eT_out, eT_2]; simp [lv]

theorem srcA : SRuns (cA pE e mac) (Prog.timeBoundT (ciA (Ni pE e mac) (Cipher.paramsWord pE)
      (lsE pE)) (ℓi pE e mac)) (C1 pE e)
    (fun s => ProbOracleComp.sample ((embedF (eW (Em e)) s) <$>
      Prog.denote (ciA (Ni pE e mac) (Cipher.paramsWord pE) (lsE pE)) (fun i => s (eW (Em e) i)))) :=
  ((srunsView (Em e) _ (wf_of_lf _ (lf_ciA _ _ _)) (ℓi pE e mac)).lift).mono le_rfl
    fun s ⟨q, ko, hk, hs⟩ => by
      subst hs; rw [G_comp]
      have h := Ni_ge pE e mac
      have := length_encS_le hk
      refine fits_upd (fits_lv (by simp) (show _ ≤ 4 * Ni pE e mac + 8 by omega)) 39 ?_
      show _ ≤ 4 * Ni pE e mac + 8
      rw [List.length_take]; omega

theorem srcM : SRuns (cM e) (machTime (Em e)) (CM pE e)
    (fun s => ProbOracleComp.sample ((fun w => Function.update s (eB (Em e) (outW (Em e))) w) <$>
      (Em e).machine.run (ProbComp.uniform Bool) (fun o => o.elim0) (Em e).time
        (s (eB (Em e) (inW (Em e)))))) :=
  ((srunsMach (Em e) (eB (Em e))).lift).mono le_rfl fun s ⟨q, k, _, _, hs⟩ => by
    subst hs
    intro j hj
    by_cases hjo : j = outW (Em e)
    · subst hjo
      rw [eB_outW, G_eW, W2_blank pE _ _ _ (by decide) (by decide) (by decide)]
    · exact G_big q _ _ (by rw [eB_other _ j hj hjo]; omega)

theorem fits_W3 {k q w : List Bool} (hk : k.length = pE.keyLen) (hw : w.length ≤ (Em e).time)
    (hq : okC pE q = true) : Fits (W3 pE k q w) (ℓi pE e mac) := by
  have h := Ni_ge pE e mac
  have hq' := take_eq_of_okC pE q hq
  have hql : q.length ≤ LcE pE := by
    unfold okC at hq; have := le_maxL _ (of_decide_eq_true hq); unfold LcE; omega
  refine fits_upd ?_ 41 (show _ ≤ 4 * Ni pE e mac + 8 by omega)
  intro j
  show (W2 pE (some k) q j).length ≤ 4 * Ni pE e mac + 8
  by_cases j2 : j = 2
  · subst j2; simp [W2, vC, encS, hk]; omega
  · by_cases j29 : j = 29
    · subst j29; rw [W2_29]; simp [EtMM.flagW]; split_ifs <;> simp
    · by_cases j40 : j = 40
      · subst j40; rw [W2_some_40 pE k q hq, len_enc3]; omega
      · rw [W2_blank pE _ _ _ j2 j29 j40]; simp

theorem srcB : SRuns (cB pE e mac) (Prog.timeBoundT (ciB (Ni pE e mac) (limS mac)) (ℓi pE e mac))
    (C3 pE e)
    (fun s => ProbOracleComp.sample ((embedF (eW (Em e)) s) <$>
      Prog.denote (ciB (Ni pE e mac) (limS mac)) (fun i => s (eW (Em e) i)))) :=
  ((srunsView (Em e) _ (wf_of_lf _ (lf_ciB _ _)) (ℓi pE e mac)).lift).mono le_rfl
    fun s ⟨q, k, w, hk, hq, hw, hs⟩ => by
      subst hs; rw [G_comp]; exact fits_W3 pE e mac hk hw hq

/-- The query sent to the host: the ciphertext on view `8`. -/
def Qc (s : Fin (nT (Em e)) → List Bool) : List Bool := s (eW (Em e) 8)

theorem srcQ : SRuns (cQ e) (queryTime (Em e).time (limS mac)) (C4 pE e mac)
    (fun s => (fun w => Function.update s (eQ (Em e) tOut) (w.take (limS mac))) <$>
      ProbOracleComp.query ((0 : Fin 1), Qc e s)) :=
  (srunsQuery (0 : Fin 1) (eQ (Em e)) (limS mac) (Em e).time (Qc e)).mono le_rfl
    fun s ⟨q, k, w, _, _, hw, hs⟩ => by
      subst hs
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [eQ_in, G_eW, Qc, G_eW]; simp [W4, vB]
      · rw [Qc, G_eW]; simp only [W4, vB]; simp
        exact (length_dec1_le w).trans hw
      · rw [eQ_out, G_eW]; simp [W4, vB]
      · rw [eQ_2, G_eW]; simp [W4, vB]

theorem fits_W5 {k w R : List Bool} (hk : k.length = pE.keyLen) (hw : w.length ≤ (Em e).time)
    (hR : R.length ≤ limS mac) : Fits (W5 mac k w R) (ℓi pE e mac) := by
  have h := Ni_ge pE e mac
  have hd := (length_dec1_le w).trans hw
  refine fits_upd ?_ 37 (show _ ≤ 4 * Ni pE e mac + 8 by omega)
  intro j
  simp only [W4, vB, ℓi]
  split_ifs <;> simp <;> omega

theorem srcC : SRuns (cC pE e mac) (Prog.timeBoundT (ciC (Ni pE e mac)) (ℓi pE e mac)) (C5 pE e mac)
    (fun s => ProbOracleComp.sample ((embedF (eW (Em e)) s) <$>
      Prog.denote (ciC (Ni pE e mac)) (fun i => s (eW (Em e) i)))) :=
  ((srunsView (Em e) _ (wf_of_lf _ (lf_ciC _)) (ℓi pE e mac)).lift).mono le_rfl
    fun s ⟨q, k, w, R, hk, _, hw, hR, hs⟩ => by
      subst hs; rw [G_comp]; exact fits_W5 pE e mac hk hw hR

theorem srcZ : SRuns (cZ e) (Prog.timeBoundT (Prog.nop (2 : Fin 42)) (ℓi pE e mac)) (CZ pE e)
    (fun s => ProbOracleComp.sample ((embedF (eW (Em e)) s) <$>
      Prog.denote (Prog.nop (2 : Fin 42)) (fun i => s (eW (Em e) i)))) :=
  ((srunsView (Em e) _ (wf_of_lf _ lf_nop2) (ℓi pE e mac)).lift).mono le_rfl
    fun s ⟨q, ko, hk, hg, hs⟩ => by
      subst hs; rw [G_comp]
      have h := Ni_ge pE e mac
      have := length_encS_le hk
      intro j
      show (W2 pE ko q j).length ≤ 4 * Ni pE e mac + 8
      by_cases j2 : j = 2
      · subst j2; simp only [W2, vC, if_true]; omega
      · by_cases j29 : j = 29
        · subst j29; rw [W2_29, hg]; simp [EtMM.flagW]
        · by_cases j40 : j = 40
          · subst j40; simp only [W2, vC, gC_V, hg]; simp
          · rw [W2_blank pE _ _ _ j2 j29 j40]; simp

end CIParams

end Foundations.EtMR
