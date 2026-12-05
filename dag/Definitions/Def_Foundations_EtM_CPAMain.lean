import Definitions.Def_Foundations_EtM_CPARed

/-!
# The handler routines of `B_cpa` and their laws

The channel-`0` routine `mainM` of the CPA reduction of Theorem 9.2 (`Def_Foundations_EtM_CPARed`)
as a composition of phases on stores (`Def_Foundations_MachineRoutine`), its specification
(`sruns_main`), and its law against the host's challenger: on the store
`layout q [] (encS ko)` it acts as the emulated challenger `EtM.cpaEmu` with the key `k_m` drawn
at the fetch (`law_main`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

namespace Foundations.EtMR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM

/-! ### Encoded handler states -/

/-- The handler state: the key, once drawn. -/
def encS : Option (List Bool) → List Bool
  | none => []
  | some k => true :: k

/-- The invariant of the handler state: the key has `n` bits. -/
def InvK (n : ℕ) (ko : Option (List Bool)) : Prop := ∀ k, ko = some k → k.length = n

theorem length_encS_le {n : ℕ} {ko : Option (List Bool)} (h : InvK n ko) : (encS ko).length ≤ n + 1 := by
  rcases ko with _ | k
  · simp [encS]
  · simp [encS, h k rfl]

/-! ### Bounded views -/

theorem fits_upd {v : Fin 42 → List Bool} {B : ℕ} (hv : Fits v fun _ => B) (i : Fin 42)
    {x : List Bool} (hx : x.length ≤ B) : Fits (Function.update v i x) fun _ => B := by
  intro j
  by_cases h : j = i
  · subst h; simpa using hx
  · rw [Function.update_of_ne h]; exact hv j

theorem fits_lv {a w : List Bool} {B : ℕ} (ha : a.length ≤ B) (hw : w.length ≤ B) :
    Fits (lv a w) fun _ => B := by
  intro j
  simp only [lv]
  split_ifs <;> simp [ha, hw]

theorem fits_vA {T0 lim : ℕ} {lens : Finset ℕ} {st C : List Bool} {B : ℕ} (hs : st.length ≤ B)
    (hC : 2 * C.length + 1 + lim ≤ B) : Fits (vA T0 lim lens st C) fun _ => B := by
  intro j
  simp only [vA]
  split_ifs with h1 h2 h3 h4 h5
  · exact hs
  · unfold EtMM.flagW; split_ifs <;> simp <;> omega
  · simp; omega
  · simp
  · simp

/-! ### The parameters of `B_cpa` -/

section Params

variable (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig) (mac : Impl MAC.sig)

/-- The signing machine. -/
abbrev Sm : Machine := mac.machine MAC.Alg.sign

/-- The longest ciphertext of the host. -/
def limE : ℕ := (e.machine Cipher.Alg.enc).time

/-- The bound of the variable-length words of the programs. -/
def Nc : ℕ := Lq pE.msgLens + limE e + pM.keyLen + (Sm mac).time + (MAC.paramsWord pM).length + 3

/-- The bound of the view tapes. -/
def Nf : ℕ := 4 * Nc pE pM e mac + 8

/-- The sorted message lengths. -/
noncomputable def lsE : List ℕ := pE.msgLens.sort (· ≤ ·)

end Params

/-! ### Program facts -/

section Facts

theorem lf_keepP (ks : List (Fin 42)) : (keepP ks).LoopFree := lf_clrs _
theorem cf_keepP (ks : List (Fin 42)) : (keepP ks).CoinFree := cf_clrs _

theorem lf_nop2 : (Prog.nop (2 : Fin 42)).LoopFree := by simp [Prog.nop, Prog.LoopFree]
theorem cf_nop2 : (Prog.nop (2 : Fin 42)).CoinFree := rfl
theorem cf_nop' (j : Fin 42) : (Prog.nop j).CoinFree := rfl
theorem lf_nop' (j : Fin 42) : (Prog.nop j).LoopFree := by simp [Prog.nop, Prog.LoopFree]

theorem cf_ifBit' {j : Fin 42} {p q : Prog 42} (hp : p.CoinFree) (hq : q.CoinFree) :
    (Prog.ifBit j p q).CoinFree := by
  simp only [Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at hp hq ⊢; exact ⟨hp, hq⟩
theorem cf_ifBlank' {j : Fin 42} {p q : Prog 42} (hp : p.CoinFree) (hq : q.CoinFree) :
    (Prog.ifBlank j p q).CoinFree := by
  simp only [Prog.CoinFree, Prog.coinFreeB, Bool.and_eq_true] at hp hq ⊢; exact ⟨hp, hq⟩

theorem lf_stA (N T0 lim : ℕ) (Ls : List ℕ) : (stA N T0 lim Ls).LoopFree :=
  ⟨trivial, lf_frmN _ _ _, lf_parseP _ _ _, trivial, trivial, trivial, trivial, trivial,
    ⟨⟨⟨lf_nop' _, trivial⟩, lf_nop' _⟩, lf_nop' _⟩,
    ⟨⟨trivial, lf_frmN _ _ _, DHM.lf_emitW _ _⟩, lf_nop' _⟩, lf_keepP _⟩

theorem cf_stA (N T0 lim : ℕ) (Ls : List ℕ) : (stA N T0 lim Ls).CoinFree := by
  unfold stA
  refine cf_seq2 (cf_prim' _) (cf_seq2 (cf_frmN _ _ _) (cf_seq2 (cf_parseP _ _ _) (cf_seq2
    (cf_prim' _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_prim' _) (cf_seq2
    (cf_prim' _) (cf_seq2 ?_ (cf_seq2 ?_ (cf_keepP _))))))))))
  · exact cf_ifBit' (cf_ifBit' (cf_ifBlank' (cf_nop' _) (cf_prim' _)) (cf_nop' _)) (cf_nop' _)
  · exact cf_ifBit' (cf_seq2 (cf_prim' _) (cf_seq2 (cf_frmN _ _ _) (cf_emitW42 _ _))) (cf_nop' _)

theorem lf_stB (pw : List Bool) (N : ℕ) : (stB pw N).LoopFree :=
  ⟨trivial, trivial, DHM.lf_emitW _ _, lf_frmN _ _ _, trivial, lf_frmN _ _ _, trivial⟩

theorem cf_stB (pw : List Bool) (N : ℕ) : (stB pw N).CoinFree :=
  cf_seq2 (cf_prim' _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_emitW42 _ _) (cf_seq2 (cf_frmN _ _ _)
    (cf_seq2 (cf_prim' _) (cf_seq2 (cf_frmN _ _ _) (cf_prim' _))))))

theorem lf_stC (N : ℕ) : (stC N).LoopFree :=
  ⟨lf_dec1P _ _ _ _ _ _ _ _, lf_frmN _ _ _, lf_frmN _ _ _, lf_keepP _⟩

theorem cf_stC (N : ℕ) : (stC N).CoinFree :=
  cf_seq2 (cf_dec1P _ _ _ _ _ _ _ _) (cf_seq2 (cf_frmN _ _ _) (cf_seq2 (cf_frmN _ _ _) (cf_keepP _)))

end Facts

/-! ### The main routine of `B_cpa` -/

section Main

variable (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig) (mac : Impl MAC.sig)

/-- The bound function of the view phases. -/
def ℓf : Fin 42 → ℕ := fun _ => Nf pE pM e mac

/-- The phases. -/
noncomputable def mT := takePhase (Op := Fin 1) (Lq pE.msgLens) (eT (Sm mac))
noncomputable def mA := liftOps (ops' := 1) (viewPhase (Sm mac)
  (stA (Nc pE pM e mac) (Lq pE.msgLens) (limE e) (lsE pE)))
noncomputable def mQ := queryPhase (0 : Fin 1) (eQ (Sm mac))
noncomputable def mB := liftOps (ops' := 1) (viewPhase (Sm mac) (stB (MAC.paramsWord pM) (Nc pE pM e mac)))
noncomputable def mM := liftOps (ops' := 1) (machPhase (Sm mac) (eB (Sm mac)))
noncomputable def mC := liftOps (ops' := 1) (viewPhase (Sm mac) (stC (Nc pE pM e mac)))
noncomputable def mZ := liftOps (ops' := 1) (viewPhase (Sm mac) (Prog.nop 2))

/-- **The channel-`0` routine of `B_cpa`.** -/
noncomputable def mainM :=
  ((mT pE mac).seq (mA pE pM e mac)).seq (MultiTapePTM.branch (eW (Sm mac) 29)
    ((((mQ mac).seq (mB pE pM e mac)).seq (mM mac)).seq (mC pE pM e mac)) (mZ mac))

end Main

/-! ### Support of the phases -/

section Supp

variable {n : ℕ} {Op : Type} [DecidableEq Op]

theorem supp_bind {α β : Type} {F : ProbOracleComp (fun _ : Op × List Bool => List Bool) α}
    {G : α → ProbOracleComp (fun _ : Op × List Bool => List Bool) β} {b : β}
    (h : Supp (F >>= G) b) : ∃ a, Supp F a ∧ Supp (G a) b := by
  obtain ⟨σ, O, u, u', h⟩ := h
  rw [ProbOracleComp.runWith_bind] at h
  obtain ⟨⟨a, u''⟩, ha, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
  exact ⟨a, ⟨σ, O, u, u'', ha⟩, ⟨σ, O, u'', u', hb⟩⟩

variable (Mc : Machine)

theorem supp_view {P : Prog 42} (hP : P.CoinFree) {q : List Bool} {v : Fin 42 → List Bool}
    {a : Fin (nT Mc) → List Bool}
    (h : Supp (Op := Op) (ProbOracleComp.sample ((embedF (eW Mc) (G Mc q v)) <$>
      Prog.denote P (fun i => G Mc q v (eW Mc i)))) a) : a = G Mc q (run P v) := by
  have := supp_sample h
  rw [eval_view, law_cf P hP, PMF.pure_map, PMF.support_pure] at this
  exact this

theorem eval_viewCF {P : Prog 42} (hP : P.CoinFree) (q : List Bool) (v : Fin 42 → List Bool) :
    ProbComp.eval ((embedF (eW Mc) (G Mc q v)) <$> Prog.denote P (fun i => G Mc q v (eW Mc i))) =
      PMF.pure (G Mc q (run P v)) := by
  rw [eval_view, law_cf P hP, PMF.pure_map]

end Supp

/-! ### The views of the main routine -/

section Views

variable (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig) (mac : Impl MAC.sig)

/-- After the prefix phase. -/
def V1 (ko : Option (List Bool)) (q : List Bool) : Fin 42 → List Bool :=
  Function.update (lv [] (encS ko)) 39 (q.take (Lq pE.msgLens + 1))

/-- After stage A. -/
noncomputable def V2 (ko : Option (List Bool)) (q : List Bool) : Fin 42 → List Bool :=
  vA (Lq pE.msgLens) (limE e) pE.msgLens (encS ko) (q.take (Lq pE.msgLens + 1))

/-- After the query phase. -/
noncomputable def V3 (k q R : List Bool) : Fin 42 → List Bool :=
  Function.update (V2 pE e (some k) q) 37 R

/-- After stage B. -/
noncomputable def V4 (k q R : List Bool) : Fin 42 → List Bool :=
  Function.update (Function.update (V3 pE e k q R) 36 []) 40
    (encodeTuple [MAC.paramsWord pM, k, R])

/-- After the machine phase. -/
noncomputable def V5 (k q R w : List Bool) : Fin 42 → List Bool :=
  Function.update (V4 pE pM e k q R) 41 w

/-- The query is well formed. -/
noncomputable def okQ (q : List Bool) : Bool := (CPACipher.lorPair pE false q).isSome

theorem gA_V (ko : Option (List Bool)) (q : List Bool) :
    gA (Lq pE.msgLens) pE.msgLens (encS ko) (q.take (Lq pE.msgLens + 1)) =
      (okQ pE q && decide (ko ≠ none)) := by
  rw [gA_eq pE q _ _ (by unfold Lq; omega), okQ]
  congr 1
  rcases ko with _ | k <;> simp [encS]

theorem V2_29 (ko : Option (List Bool)) (q : List Bool) :
    V2 pE e ko q 29 = EtMM.flagW (okQ pE q && decide (ko ≠ none)) := by
  simp [V2, vA, gA_V]

/-- The predicates of the phases. -/
def P0 (s : Fin (nT (Sm mac)) → List Bool) : Prop :=
  ∃ q ko, InvK pM.keyLen ko ∧ s = G (Sm mac) q (lv [] (encS ko))
def P1 (s : Fin (nT (Sm mac)) → List Bool) : Prop :=
  ∃ q ko, InvK pM.keyLen ko ∧ s = G (Sm mac) q (V1 pE ko q)
noncomputable def PQ (s : Fin (nT (Sm mac)) → List Bool) : Prop :=
  ∃ q k, k.length = pM.keyLen ∧ okQ pE q = true ∧ s = G (Sm mac) q (V2 pE e (some k) q)
noncomputable def P3 (s : Fin (nT (Sm mac)) → List Bool) : Prop :=
  ∃ q k R, k.length = pM.keyLen ∧ okQ pE q = true ∧ R.length ≤ limE e ∧
    s = G (Sm mac) q (V3 pE e k q R)
noncomputable def P4 (s : Fin (nT (Sm mac)) → List Bool) : Prop :=
  ∃ q k R, k.length = pM.keyLen ∧ okQ pE q = true ∧ R.length ≤ limE e ∧
    s = G (Sm mac) q (V4 pE pM e k q R)
noncomputable def P5 (s : Fin (nT (Sm mac)) → List Bool) : Prop :=
  ∃ q k R w, k.length = pM.keyLen ∧ okQ pE q = true ∧ R.length ≤ limE e ∧
    w.length ≤ (Sm mac).time ∧ s = G (Sm mac) q (V5 pE pM e k q R w)
noncomputable def PZ (s : Fin (nT (Sm mac)) → List Bool) : Prop :=
  ∃ q ko, InvK pM.keyLen ko ∧ (okQ pE q && decide (ko ≠ none)) = false ∧
    s = G (Sm mac) q (V2 pE e ko q)

end Views

/-! ### The specification of the main routine -/

section Spec

theorem eT_out (Mc : Machine) : eT Mc tOut = eW Mc 39 := rfl
theorem eT_in (Mc : Machine) : eT Mc tIn = 0 := rfl
theorem eT_2 (Mc : Machine) : eT Mc 2 = eW Mc 38 := rfl
theorem eQ_out (Mc : Machine) : eQ Mc tOut = eW Mc 37 := rfl
theorem eQ_in (Mc : Machine) : eQ Mc tIn = eW Mc 36 := rfl
theorem eQ_2 (Mc : Machine) : eQ Mc 2 = eW Mc 35 := rfl

variable (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig) (mac : Impl MAC.sig)

theorem Nc_ge : Lq pE.msgLens + limE e + pM.keyLen + (Sm mac).time +
    (MAC.paramsWord pM).length + 3 ≤ Nc pE pM e mac := le_rfl

theorem take_V1 (q : List Bool) (ko : Option (List Bool)) :
    Function.update (G (Sm mac) q (lv [] (encS ko))) (eT (Sm mac) tOut)
      ((G (Sm mac) q (lv [] (encS ko)) (eT (Sm mac) tIn)).take (Lq pE.msgLens + 1)) =
      G (Sm mac) q (V1 pE ko q) := by
  rw [eT_out, eT_in, G_zero, update_G]; rfl

theorem run_V1 (q : List Bool) (ko : Option (List Bool)) :
    run (stA (Nc pE pM e mac) (Lq pE.msgLens) (limE e) (lsE pE)) (V1 pE ko q) = V2 pE e ko q := by
  have h := Nc_ge pE pM e mac
  exact run_stA _ _ _ pE.msgLens _ _ (by rw [List.length_take]; omega)

/-- The phases as phases on stores. -/
theorem srT : SRuns (mT pE mac) (takeTime (Lq pE.msgLens)) (P0 pM mac)
    (fun s => pure (Function.update s (eT (Sm mac) tOut)
      ((s (eT (Sm mac) tIn)).take (Lq pE.msgLens + 1)))) :=
  (srunsTake (Op := Fin 1) _ _).mono le_rfl fun s ⟨q, ko, _, hs⟩ => by
    subst hs; rw [eT_out, eT_2]; simp [lv]

theorem fits_V1 {q : List Bool} {ko : Option (List Bool)} (hk : InvK pM.keyLen ko) :
    Fits (fun i => G (Sm mac) q (V1 pE ko q) (eW (Sm mac) i)) (ℓf pE pM e mac) := by
  rw [G_comp]
  have h := Nc_ge pE pM e mac
  have := length_encS_le hk
  refine fits_upd (fits_lv (by simp) (show _ ≤ 4 * Nc pE pM e mac + 8 by omega)) 39 ?_
  show _ ≤ 4 * Nc pE pM e mac + 8
  rw [List.length_take]; omega

theorem srA : SRuns (mA pE pM e mac) (Prog.timeBoundT (stA (Nc pE pM e mac) (Lq pE.msgLens)
      (limE e) (lsE pE)) (ℓf pE pM e mac)) (P1 pE pM mac)
    (fun s => ProbOracleComp.sample ((embedF (eW (Sm mac)) s) <$>
      Prog.denote (stA (Nc pE pM e mac) (Lq pE.msgLens) (limE e) (lsE pE))
        (fun i => s (eW (Sm mac) i)))) :=
  ((srunsView (Sm mac) _ (wf_of_lf _ (lf_stA _ _ _ _)) (ℓf pE pM e mac)).lift).mono le_rfl
    fun s ⟨q, ko, hk, hs⟩ => by subst hs; exact fits_V1 pE pM e mac hk

end Spec

/-! ### The phases after stage A -/

section Spec2

variable (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig) (mac : Impl MAC.sig)

/-- The query sent to the host: the prefix read. -/
def Qf (s : Fin (nT (Sm mac)) → List Bool) : List Bool := (s 0).take (Lq pE.msgLens + 1)

theorem V2_some_36 (k q : List Bool) (hq : okQ pE q = true) :
    V2 pE e (some k) q 36 =
      MultiTapeTM.frame (q.take (Lq pE.msgLens + 1)) ++ List.replicate (limE e) true := by
  simp [V2, vA, gA_V, hq]

theorem V2_blank (ko : Option (List Bool)) (q : List Bool) (j : Fin 42) (h2 : j ≠ 2) (h29 : j ≠ 29)
    (h36 : j ≠ 36) : V2 pE e ko q j = [] := by
  simp [V2, vA, h2, h29, h36]

theorem srQ : SRuns (mQ mac) (queryTime (Lq pE.msgLens + 1) (limE e)) (PQ pE pM e mac)
    (fun s => (fun w => Function.update s (eQ (Sm mac) tOut) (w.take (limE e))) <$>
      ProbOracleComp.query ((0 : Fin 1), Qf pE mac s)) :=
  (srunsQuery (0 : Fin 1) (eQ (Sm mac)) (limE e) (Lq pE.msgLens + 1) (Qf pE mac)).mono le_rfl
    fun s ⟨q, k, _, hq, hs⟩ => by
      subst hs
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [eQ_in, G_eW, V2_some_36 pE e k q hq]; rfl
      · simp [Qf]
      · rw [eQ_out, G_eW, V2_blank pE e _ _ _ (by decide) (by decide) (by decide)]
      · rw [eQ_2, G_eW, V2_blank pE e _ _ _ (by decide) (by decide) (by decide)]

theorem fits_V2 {q : List Bool} {ko : Option (List Bool)} (hk : InvK pM.keyLen ko) :
    Fits (V2 pE e ko q) (ℓf pE pM e mac) := by
  have h := Nc_ge pE pM e mac
  have := length_encS_le hk
  refine fits_vA (show _ ≤ 4 * Nc pE pM e mac + 8 by omega)
    (show _ ≤ 4 * Nc pE pM e mac + 8 by rw [List.length_take]; omega)

theorem fits_V3 {q k R : List Bool} (hk : k.length = pM.keyLen) (hR : R.length ≤ limE e) :
    Fits (V3 pE e k q R) (ℓf pE pM e mac) := by
  have h := Nc_ge pE pM e mac
  refine fits_upd (fits_V2 pE pM e mac (fun k' hk' => by cases hk'; exact hk)) 37
    (show _ ≤ 4 * Nc pE pM e mac + 8 by omega)

theorem len_enc3 (a b c : List Bool) :
    (encodeTuple [a, b, c]).length = 2 * a.length + 2 * b.length + 2 * c.length + 3 := by
  rw [ElGamalR.length_encodeTuple]; simp; ring

theorem fits_V5 {q k R w : List Bool} (hk : k.length = pM.keyLen) (hR : R.length ≤ limE e)
    (hw : w.length ≤ (Sm mac).time) : Fits (V5 pE pM e k q R w) (ℓf pE pM e mac) := by
  have h := Nc_ge pE pM e mac
  refine fits_upd (fits_upd (fits_upd (fits_V3 pE pM e mac hk hR) 36 (by simp)) 40 ?_) 41
    (show _ ≤ 4 * Nc pE pM e mac + 8 by omega)
  show _ ≤ 4 * Nc pE pM e mac + 8
  rw [len_enc3]; omega

theorem srB : SRuns (mB pE pM e mac) (Prog.timeBoundT (stB (MAC.paramsWord pM) (Nc pE pM e mac))
      (ℓf pE pM e mac)) (P3 pE pM e mac)
    (fun s => ProbOracleComp.sample ((embedF (eW (Sm mac)) s) <$>
      Prog.denote (stB (MAC.paramsWord pM) (Nc pE pM e mac)) (fun i => s (eW (Sm mac) i)))) :=
  ((srunsView (Sm mac) _ (wf_of_lf _ (lf_stB _ _)) (ℓf pE pM e mac)).lift).mono le_rfl
    fun s ⟨q, k, R, hk, _, hR, hs⟩ => by subst hs; rw [G_comp]; exact fits_V3 pE pM e mac hk hR

theorem srM : SRuns (mM mac) (machTime (Sm mac)) (P4 pE pM e mac)
    (fun s => ProbOracleComp.sample ((fun w => Function.update s (eB (Sm mac) (outW (Sm mac))) w) <$>
      (Sm mac).machine.run (ProbComp.uniform Bool) (fun o => o.elim0) (Sm mac).time
        (s (eB (Sm mac) (inW (Sm mac)))))) :=
  ((srunsMach (Sm mac) (eB (Sm mac))).lift).mono le_rfl fun s ⟨q, k, R, _, _, _, hs⟩ => by
    subst hs
    intro j hj
    by_cases hjo : j = outW (Sm mac)
    · subst hjo
      rw [eB_outW, G_eW]
      simp [V4, V3, Function.update_apply, V2_blank pE e _ _ (41 : Fin 42) (by decide) (by decide)
        (by decide)]
    · exact G_big q _ _ (by rw [eB_other _ j hj hjo]; omega)

theorem srC : SRuns (mC pE pM e mac) (Prog.timeBoundT (stC (Nc pE pM e mac)) (ℓf pE pM e mac))
    (P5 pE pM e mac)
    (fun s => ProbOracleComp.sample ((embedF (eW (Sm mac)) s) <$>
      Prog.denote (stC (Nc pE pM e mac)) (fun i => s (eW (Sm mac) i)))) :=
  ((srunsView (Sm mac) _ (wf_of_lf _ (lf_stC _)) (ℓf pE pM e mac)).lift).mono le_rfl
    fun s ⟨q, k, R, w, hk, _, hR, hw, hs⟩ => by
      subst hs; rw [G_comp]; exact fits_V5 pE pM e mac hk hR hw

theorem srZ : SRuns (mZ mac) (Prog.timeBoundT (Prog.nop (2 : Fin 42)) (ℓf pE pM e mac))
    (PZ pE pM e mac)
    (fun s => ProbOracleComp.sample ((embedF (eW (Sm mac)) s) <$>
      Prog.denote (Prog.nop (2 : Fin 42)) (fun i => s (eW (Sm mac) i)))) :=
  ((srunsView (Sm mac) _ (wf_of_lf _ lf_nop2) (ℓf pE pM e mac)).lift).mono le_rfl
    fun s ⟨q, ko, hk, _, hs⟩ => by subst hs; rw [G_comp]; exact fits_V2 pE pM e mac hk

end Spec2

/-! ### Transitions and the main specification -/

section Main2

variable (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig) (mac : Impl MAC.sig)

theorem tT {s a : Fin (nT (Sm mac)) → List Bool} (hs : P0 pM mac s)
    (ha : Supp (Op := Fin 1) (pure (Function.update s (eT (Sm mac) tOut)
      ((s (eT (Sm mac) tIn)).take (Lq pE.msgLens + 1)))) a) : P1 pE pM mac a := by
  obtain ⟨q, ko, hk, rfl⟩ := hs
  rw [supp_pure ha, take_V1]
  exact ⟨q, ko, hk, rfl⟩

theorem tA {s a : Fin (nT (Sm mac)) → List Bool} (hs : P1 pE pM mac s)
    (ha : Supp (Op := Fin 1) (ProbOracleComp.sample ((embedF (eW (Sm mac)) s) <$>
      Prog.denote (stA (Nc pE pM e mac) (Lq pE.msgLens) (limE e) (lsE pE))
        (fun i => s (eW (Sm mac) i)))) a) :
    (a (eW (Sm mac) 29) ≠ [] → PQ pE pM e mac a) ∧ (a (eW (Sm mac) 29) = [] → PZ pE pM e mac a) := by
  obtain ⟨q, ko, hk, rfl⟩ := hs
  rw [supp_view _ (cf_stA _ _ _ _) ha, run_V1, G_eW, V2_29]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hg : (okQ pE q && decide (ko ≠ none)) = true := by
      by_contra hc; apply h; simp only [Bool.not_eq_true] at hc; rw [hc]; rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.mp hg.2
    exact ⟨q, k, hk k rfl, hg.1, rfl⟩
  · refine ⟨q, ko, hk, ?_, rfl⟩
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    rw [hc] at h
    simp [EtMM.flagW] at h

theorem tQ {s a : Fin (nT (Sm mac)) → List Bool} (hs : PQ pE pM e mac s)
    (ha : Supp ((fun w => Function.update s (eQ (Sm mac) tOut) (w.take (limE e))) <$>
      ProbOracleComp.query ((0 : Fin 1), Qf pE mac s)) a) : P3 pE pM e mac a := by
  obtain ⟨q, k, hk, hq, rfl⟩ := hs
  obtain ⟨w, -, rfl⟩ := supp_map ha
  rw [eQ_out, update_G]
  exact ⟨q, k, w.take (limE e), hk, hq, List.length_take_le _ _, rfl⟩

theorem run_V3 (k q R : List Bool) (hk : k.length = pM.keyLen) (hR : R.length ≤ limE e) :
    run (stB (MAC.paramsWord pM) (Nc pE pM e mac)) (V3 pE e k q R) = V4 pE pM e k q R := by
  have h := Nc_ge pE pM e mac
  refine run_stB _ _ _ k R ?_ ?_ ?_ ?_ ?_ (by omega) (by omega)
  · simp [V3, V2, vA, encS]
  · simp [V3, V2_blank pE e _ _ (3 : Fin 42) (by decide) (by decide) (by decide)]
  · simp [V3, V2_blank pE e _ _ (4 : Fin 42) (by decide) (by decide) (by decide)]
  · simp [V3, V2_blank pE e _ _ (40 : Fin 42) (by decide) (by decide) (by decide)]
  · simp [V3]

theorem tB {s a : Fin (nT (Sm mac)) → List Bool} (hs : P3 pE pM e mac s)
    (ha : Supp (Op := Fin 1) (ProbOracleComp.sample ((embedF (eW (Sm mac)) s) <$>
      Prog.denote (stB (MAC.paramsWord pM) (Nc pE pM e mac)) (fun i => s (eW (Sm mac) i)))) a) :
    P4 pE pM e mac a := by
  obtain ⟨q, k, R, hk, hq, hR, rfl⟩ := hs
  rw [supp_view _ (cf_stB _ _) ha, run_V3 pE pM e mac k q R hk hR]
  exact ⟨q, k, R, hk, hq, hR, rfl⟩

theorem tM {s a : Fin (nT (Sm mac)) → List Bool} (hs : P4 pE pM e mac s)
    (ha : Supp (Op := Fin 1) (ProbOracleComp.sample
      ((fun w => Function.update s (eB (Sm mac) (outW (Sm mac))) w) <$>
      (Sm mac).machine.run (ProbComp.uniform Bool) (fun o => o.elim0) (Sm mac).time
        (s (eB (Sm mac) (inW (Sm mac)))))) a) : P5 pE pM e mac a := by
  obtain ⟨q, k, R, hk, hq, hR, rfl⟩ := hs
  have h := supp_sample ha
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at h
  obtain ⟨w, hw, rfl⟩ := h
  rw [eB_outW, update_G]
  refine ⟨q, k, R, w, hk, hq, hR, ?_, rfl⟩
  exact length_le_time_of_mem (Sm mac) _ w hw

/-- The clock of the branch. -/
noncomputable def tY : ℕ := queryTime (Lq pE.msgLens + 1) (limE e) +
  Prog.timeBoundT (stB (MAC.paramsWord pM) (Nc pE pM e mac)) (ℓf pE pM e mac) +
  machTime (Sm mac) + Prog.timeBoundT (stC (Nc pE pM e mac)) (ℓf pE pM e mac) +
  Prog.timeBoundT (Prog.nop (2 : Fin 42)) (ℓf pE pM e mac)

/-- **The clock of the main routine.** -/
noncomputable def tMain : ℕ := takeTime (Lq pE.msgLens) +
  Prog.timeBoundT (stA (Nc pE pM e mac) (Lq pE.msgLens) (limE e) (lsE pE)) (ℓf pE pM e mac) +
  (tY pE pM e mac + 1)

/-- **The specification of the main routine.** -/
theorem sruns_main : ∃ F, SRuns (mainM pE pM e mac) (tMain pE pM e mac) (P0 pM mac) F ∧
    ∀ s, F s = (pure (Function.update s (eT (Sm mac) tOut)
      ((s (eT (Sm mac) tIn)).take (Lq pE.msgLens + 1))) >>=
      fun s => ProbOracleComp.sample ((embedF (eW (Sm mac)) s) <$>
        Prog.denote (stA (Nc pE pM e mac) (Lq pE.msgLens) (limE e) (lsE pE))
          (fun i => s (eW (Sm mac) i)))) >>= fun s' =>
      if s' (eW (Sm mac) 29) = [] then
        ProbOracleComp.sample ((embedF (eW (Sm mac)) s') <$>
          Prog.denote (Prog.nop (2 : Fin 42)) (fun i => s' (eW (Sm mac) i)))
      else ((((fun w => Function.update s' (eQ (Sm mac) tOut) (w.take (limE e))) <$>
        ProbOracleComp.query ((0 : Fin 1), Qf pE mac s')) >>= fun s =>
        ProbOracleComp.sample ((embedF (eW (Sm mac)) s) <$>
          Prog.denote (stB (MAC.paramsWord pM) (Nc pE pM e mac)) (fun i => s (eW (Sm mac) i)))) >>=
        fun s => ProbOracleComp.sample ((fun w => Function.update s (eB (Sm mac) (outW (Sm mac))) w) <$>
          (Sm mac).machine.run (ProbComp.uniform Bool) (fun o => o.elim0) (Sm mac).time
            (s (eB (Sm mac) (inW (Sm mac)))))) >>=
        fun s => ProbOracleComp.sample ((embedF (eW (Sm mac)) s) <$>
          Prog.denote (stC (Nc pE pM e mac)) (fun i => s (eW (Sm mac) i))) := by
  have hQB := (srQ pE pM e mac).seq (srB pE pM e mac) fun s hs a ha => tQ pE pM e mac hs ha
  have hQBM := hQB.seq (srM pE pM e mac) fun s hs a ha => by
    obtain ⟨a', h1, h2⟩ := supp_bind ha
    exact tB pE pM e mac (tQ pE pM e mac hs h1) h2
  have hY := hQBM.seq (srC pE pM e mac) fun s hs a ha => by
    obtain ⟨a', h1, h2⟩ := supp_bind ha
    obtain ⟨a'', h3, h4⟩ := supp_bind h1
    exact tM pE pM e mac (tB pE pM e mac (tQ pE pM e mac hs h3) h4) h2
  have hBr := SRuns.branch (eW (Sm mac) 29) (hY.mono (t' := tY pE pM e mac)
      (by unfold tY; omega) fun s h => h)
    ((srZ pE pM e mac).mono (t' := tY pE pM e mac) (by unfold tY; omega) fun s h => h)
  have hTA := (srT pE pM mac).seq (srA pE pM e mac) fun s hs a ha => tT pE pM mac hs ha
  have hAll := hTA.seq hBr fun s hs a ha => by
    obtain ⟨a', h1, h2⟩ := supp_bind ha
    exact tA pE pM e mac (tT pE pM mac hs h1) h2
  exact ⟨_, hAll, fun s => rfl⟩

end Main2

/-! ### The law of the main routine -/

section Law

variable (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig)
  (mac : Impl MAC.sig)

theorem sign_eq (k c : List Bool) :
    MAC.sign pM mac k c =
      ((Sm mac).run (encodeTuple [MAC.paramsWord pM, k, c])).map StreamCipher.dec1 :=
  Glue.out1_eq_map mac MAC.Alg.sign rfl _ _

theorem lorPair_params (q : List Bool) :
    CPACipher.lorPair (EtM.params secBits pE pM) false q = CPACipher.lorPair pE false q := rfl

/-- **The joint oracle on channel `0`**: with the key `k` drawn, the emulated challenger
`cpaEmu` with `S(k, ·)`; before the key is drawn, the empty word. -/
noncomputable def oj0 {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (q : List Bool)
    (ko : Option (List Bool)) (u : τ) : PMF (List Bool × (Option (List Bool) × τ)) :=
  match ko with
  | none => PMF.pure ([], (none, u))
  | some k => (EtM.cpaEmu (EtM.params secBits pE pM) (MAC.sign pM mac k) O' (0, q) u).map
      fun r => (r.1, (some k, r.2))

theorem V2_false (ko : Option (List Bool)) (q : List Bool)
    (h : (okQ pE q && decide (ko ≠ none)) = false) : V2 pE e ko q = lv [] (encS ko) := by
  funext i
  simp only [V2, vA, gA_V, h, lv]
  by_cases h1 : i = 1
  · subst h1; simp
  · by_cases h2 : i = 2
    · subst h2; simp
    · simp [h1, h2, EtMM.flagW]

theorem V5_end (k q R w : List Bool) (hk : k.length = pM.keyLen) (hR : R.length ≤ limE e)
    (hw : w.length ≤ (Sm mac).time) :
    run (stC (Nc pE pM e mac)) (V5 pE pM e k q R w) =
      lv (encodeTuple [R, StreamCipher.dec1 w]) (true :: k) := by
  have h := Nc_ge pE pM e mac
  refine run_stC _ _ R w _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega)
  · simp [V5, V4, V3, V2_blank pE e _ _ (1 : Fin 42) (by decide) (by decide) (by decide)]
  · simp [V5, V4, V3, V2, vA, encS]
  · simp [V5, V4, V3, V2_blank pE e _ _ (7 : Fin 42) (by decide) (by decide) (by decide)]
  · simp [V5, V4, V3, V2_blank pE e _ _ (10 : Fin 42) (by decide) (by decide) (by decide)]
  · simp [V5, V4, V3, V2_blank pE e _ _ (12 : Fin 42) (by decide) (by decide) (by decide)]
  · simp [V5, V4, V3]
  · simp [V5]

end Law

end Foundations.EtMR
