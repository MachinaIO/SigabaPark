import Definitions.Def_Foundations_EtM_CIFinal
import Definitions.Def_Foundations_EtM_RedCost
import Definitions.Def_Foundations_CW_Adder

/-!
# The evaluation routine of the Carter–Wegman PRF adversary

Boneh–Shoup (v0.6), Theorem 7.9 (p. 270), the PRF adversary `B_F`: it draws `k₁` and answers a
signing query `m` of the MAC adversary with `(r, H(k₁, m) + f(r))`, `r ←R {0,1}^n`, querying its
own PRF challenger `f` at `r`. The reduction of `Def_Foundations_CW_RedFinal` delegates the
computation `(r, m) ↦ H(k₁, m) + f(r)` to an **evaluation routine** of an outer forwarding layer.
This file builds that routine (on the tapes of `Def_Foundations_EtM_RedCore`, the machine block
being the hash machine) and proves its specification and law:

* the prefix `C` of `L_q + 1` bits of the query (`L_q = n + max msgLens`), `r := take n C`,
  `m := drop n C`;
* stage `eA`: the flag "the key is drawn" (view `29`), `r` on view `8` and
  `encodeTuple [pw_H, k₁, m]` on view `40`;
* on the flag: `machPhase H`, stage `evB` (`h := dec1 w` on view `24`, the query `r`), the query
  phase (the answer `y`), stage `eC` (the answer `addTag m' h y`, `Def_Foundations_CW_Adder`);
* otherwise the empty answer.

`law_evMain`: the routine realizes the joint oracle `ojE` (`(some k₁, u) ↦ H(k₁, m) + f(r)`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.CWR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR

/-! ### Stage A -/

section EA

variable (N n : ℕ) (pw : List Bool)

/-- **Stage A of the evaluation routine**: the flag (key drawn) on view `29`; then `r = take n C` on
view `8` and `encodeTuple [pw, k, drop n C]` on view `40`. -/
def eA : Prog 42 :=
  .ifBlank 2 (Prog.nop 29) (.prim (.snoc 29 true)) ⨾
    .ifBit 29 (.prim (.copy 3 39) ⨾ NumberKit.moveN 8 3 n ⨾ .prim (.copy 4 2) ⨾ .prim (.tail 4) ⨾
      NumberKit.emitW 40 (MultiTapeTM.frame pw) ⨾ frmN 40 4 N ⨾ frmN 40 3 N) (Prog.nop 29) ⨾
    keepP [1, 2, 8, 29, 40]

/-- The view after stage A. -/
def vE (pw : List Bool) (n : ℕ) (st C : List Bool) : Fin 42 → List Bool :=
  fun i => if i = 2 then st else if i = 8 then (if st ≠ [] then C.take n else [])
    else if i = 29 then EtMM.flagW (decide (st ≠ []))
    else if i = 40 then (if st ≠ [] then encodeTuple [pw, st.tail, C.drop n] else []) else []

theorem run_eA (st C : List Bool) (hC : C.length ≤ N) (hst : st.length ≤ N + 1) :
    run (eA N n pw) (Function.update (lv [] st) 39 C) = vE pw n st C := by
  set v₀ := Function.update (lv [] st) 39 C with hv₀
  have e2 : v₀ 2 = st := by simp [hv₀, lv]
  have e29 : v₀ 29 = [] := by simp [hv₀, lv]
  by_cases hs : st = []
  · subst hs
    simp only [eA, run_seq, run_ifBlank, run_ifBit, e2, if_true, run_nop]
    simp only [e29, hd, if_false]
    funext i
    rw [run_keepP]
    simp only [vE, ne_eq, not_true_eq_false, if_false, decide_false, EtMM.flagW]
    by_cases hi : i ∈ [1, 2, 8, 29, 40]
    · rw [if_pos hi]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [hv₀, lv]
    · rw [if_neg hi]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2]
  · have hA : run (Prog.ifBlank 2 (Prog.nop 29) (.prim (.snoc 29 true))) v₀ =
        Function.update v₀ 29 [true] := by
      rw [run_ifBlank, if_neg (by rw [e2]; exact hs), run_prim]
      simp [Prim.apply, e29]
    simp only [eA, run_seq]
    rw [hA, run_ifBit, if_pos (by simp [hd])]
    simp only [run_seq, run_prim, Prim.apply, NumberKit.run_emitW]
    rw [NumberKit.run_moveN (show (8 : Fin 42) ≠ 3 by decide)]
    rw [run_frmN (o := 40) (a := 4) (by decide) N _ (by simp [Function.update_apply, e2]; omega)]
    rw [run_frmN (o := 40) (a := 3) (by decide) N _ (by
      simp [Function.update_apply, hv₀]; omega)]
    funext i
    rw [run_keepP]
    simp only [vE, ne_eq, hs, not_false_eq_true, if_true, decide_true, EtMM.flagW]
    by_cases hi : i ∈ [1, 2, 8, 29, 40]
    · rw [if_pos hi]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;>
        simp [hv₀, lv, Function.update_apply, encodeTuple_cons, encodeTuple_nil]
    · rw [if_neg hi]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2]

end EA

/-! ### Stages B and C -/

section EBC

/-- **Stage B**: `h := dec1 w` on view `24` (`w` on view `41`), the query `frame r ++ 1^lim` on
view `36` (`r` on view `8`). -/
def evB (N lim : ℕ) : Prog 42 :=
  dec1P 41 24 9 10 11 12 13 N ⨾ .prim (.copy 3 8) ⨾ frmN 36 3 N ⨾
    NumberKit.emitW 36 (List.replicate lim true) ⨾ keepP [1, 2, 8, 24, 29, 36]

/-- The view after stage B. -/
def vB' (lim : ℕ) (st h r : List Bool) : Fin 42 → List Bool :=
  fun i => if i = 2 then st else if i = 8 then r else if i = 24 then h else if i = 29 then [true]
    else if i = 36 then MultiTapeTM.frame r ++ List.replicate lim true else []

theorem dist7E : Dist7 (41 : Fin 42) 24 9 10 11 12 13 := by constructor <;> decide

theorem run_eB (N lim : ℕ) (v : Store 42) (st r w : List Bool) (h1 : v 1 = []) (h2 : v 2 = st)
    (h29 : v 29 = [true]) (h8 : v 8 = r) (h24 : v 24 = []) (h11 : v 11 = []) (h13 : v 13 = [])
    (h36 : v 36 = []) (h3 : v 3 = []) (h41 : v 41 = w) (hw : w.length ≤ N) (hr : r.length ≤ N) :
    run (evB N lim) v = vB' lim st (StreamCipher.dec1 w) r := by
  set s1 := run (dec1P 41 24 9 10 11 12 13 N) v with hs1
  have e24 : s1 24 = StreamCipher.dec1 w := by
    rw [hs1, run_dec1P dist7E N v h24 h11 h13 (by rw [h41]; exact hw), h41]
  have pres : ∀ j : Fin 42, j ≠ 24 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → s1 j = v j :=
    fun j a b c d e f => run_of_preserves _ (lf_dec1P _ _ _ _ _ _ _ _)
      (dec1P_preserves a b c d e f N) v
  have e2 : s1 2 = st := by rw [pres 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), h2]
  have e29 : s1 29 = [true] := by rw [pres 29 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), h29]
  have e36 : s1 36 = [] := by rw [pres 36 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), h36]
  have e1 : s1 1 = [] := by rw [pres 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), h1]
  have e8 : s1 8 = r := by rw [pres 8 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide), h8]
  simp only [evB, run_seq]
  rw [← hs1]
  simp only [run_prim, Prim.apply]
  rw [run_frmN (o := 36) (a := 3) (by decide) N _ (by simp [e8, hr]), NumberKit.run_emitW]
  funext i
  rw [run_keepP]
  simp only [vB']
  by_cases hi : i ∈ [1, 2, 8, 24, 29, 36]
  · rw [if_pos hi]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Function.update_apply, e1, e2, e24, e29, e36, e8]
  · rw [if_neg hi]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2]

/-- **Stage C**: the answer `addTag m' h R` (`h` on view `24`, `R` on view `37`). -/
def eC (mo : ℕ) : Prog 42 :=
  .prim (.copy 25 37) ⨾ CWA.addP mo ⨾ .prim (.copy 1 26) ⨾ keepP [1, 2]

theorem run_eC (mo : ℕ) (v : Store 42) (st h R : List Bool) (h2 : v 2 = st) (h24 : v 24 = h)
    (h37 : v 37 = R) (h26 : v 26 = []) (h30 : v 30 = []) (h31 : v 31 = []) (h32 : v 32 = [])
    (h33 : v 33 = []) :
    run (eC mo) v = lv (CarterWegman.addTag mo h R) st := by
  simp only [eC, run_seq, run_prim, Prim.apply]
  rw [CWA.run_addP mo _ (by simp [h30]) (by simp [h31]) (by simp [h32]) (by simp [h33])]
  funext j
  rw [run_keepP]
  by_cases hj1 : j = 1
  · subst hj1; simp [lv, Function.update_apply, h24, h37, h26]
  · by_cases hj2 : j = 2
    · subst hj2; simp [lv, h2]
    · simp [lv, hj1, hj2]

end EBC

/-! ### Program facts -/

section EFacts

theorem lf_eA (N n : ℕ) (pw : List Bool) : (eA N n pw).LoopFree :=
  ⟨⟨lf_nop' _, trivial⟩,
    ⟨⟨trivial, lf_moveN _ _ _, trivial, trivial, DHM.lf_emitW _ _, lf_frmN _ _ _, lf_frmN _ _ _⟩,
      lf_nop' _⟩, lf_keepP _⟩

theorem cf_eA (N n : ℕ) (pw : List Bool) : (eA N n pw).CoinFree :=
  cf_seq2 (cf_ifBlank' (cf_nop' _) (cf_prim' _)) (cf_seq2
    (cf_ifBit' (cf_seq2 (cf_prim' _) (cf_seq2 (NumberKit.coinFree_moveN _ _ _) (cf_seq2
      (cf_prim' _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_emitW42 _ _) (cf_seq2 (cf_frmN _ _ _)
        (cf_frmN _ _ _))))))) (cf_nop' _)) (cf_keepP _))

theorem lf_eB (N lim : ℕ) : (evB N lim).LoopFree :=
  ⟨lf_dec1P _ _ _ _ _ _ _ _, trivial, lf_frmN _ _ _, DHM.lf_emitW _ _, lf_keepP _⟩

theorem cf_eB (N lim : ℕ) : (evB N lim).CoinFree :=
  cf_seq2 (cf_dec1P _ _ _ _ _ _ _ _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_frmN _ _ _) (cf_seq2
    (cf_emitW42 _ _) (cf_keepP _))))

theorem lf_eC (mo : ℕ) : (eC mo).LoopFree := ⟨trivial, CWA.lf_addP _, trivial, lf_keepP _⟩

theorem cf_eC (mo : ℕ) : (eC mo).CoinFree :=
  cf_seq2 (cf_prim' _) (cf_seq2 (CWA.cf_addP _) (cf_seq2 (cf_prim' _) (cf_keepP _)))

theorem pcount_eA (N n : ℕ) (pw : List Bool) :
    pcount (eA N n pw) ≤ 10 * N + 2 * n + 2 * pw.length + 70 := by
  have := pcount_keepP [1, 2, 8, 29, 40]
  simp only [eA, pcount, pcount_frmN, DHM.pcount_emitW, Prog.length_frame, pcount_nop42,
    pcount_moveN]
  omega

theorem pcount_eB (N lim : ℕ) : pcount (evB N lim) ≤ 30 * N + lim + 100 := by
  have := pcount_keepP [1, 2, 8, 24, 29, 36]
  simp only [evB, pcount, pcount_frmN, pcount_dec1P, DHM.pcount_emitW, List.length_replicate]
  omega

theorem pcount_eC (mo : ℕ) : pcount (eC mo) ≤ 10 * mo + 60 := by
  have := pcount_keepP [1, 2]
  simp only [eC, pcount, CWA.pcount_addP]
  omega

end EFacts

/-! ### The parameters -/

section EParams

variable (pM : MAC.Params) (pF : PRF.Params) (hashKeyLen : ℕ) (eps : ℚ) (hImpl : Impl UHF.sig)

/-- The hash machine. -/
abbrev Hm : Machine := hImpl.machine UHF.Alg.hash

/-- The parameter word of the hash. -/
def pwH : List Bool := UHF.dufParamsWord (CarterWegman.dufParams pM pF hashKeyLen eps)

/-- The prefix of an evaluation query that is read: `r` and a message. -/
def LqE : ℕ := pF.inLen + maxL pM.msgLens

/-- The bound of the variable-length words of the programs. -/
def Ne : ℕ := LqE pM pF + pF.outLen + hashKeyLen + (Hm hImpl).time +
  (pwH pM pF hashKeyLen eps).length + 3

/-- The bound of the view tapes. -/
def ℓe : Fin 42 → ℕ := fun _ => 4 * Ne pM pF hashKeyLen eps hImpl + 8

theorem Ne_ge : LqE pM pF + pF.outLen + hashKeyLen + (Hm hImpl).time +
    (pwH pM pF hashKeyLen eps).length + 3 ≤ Ne pM pF hashKeyLen eps hImpl := le_rfl

/-! ### Views and predicates -/

/-- The prefix of the query. -/
def Cq (q : List Bool) : List Bool := q.take (LqE pM pF + 1)

/-- After the prefix phase. -/
def X1 (ko : Option (List Bool)) (q : List Bool) : Fin 42 → List Bool :=
  Function.update (lv [] (encS ko)) 39 (Cq pM pF q)

/-- After stage A. -/
def X2 (ko : Option (List Bool)) (q : List Bool) : Fin 42 → List Bool :=
  vE (pwH pM pF hashKeyLen eps) pF.inLen (encS ko) (Cq pM pF q)

/-- After the machine phase. -/
def X3 (k q w : List Bool) : Fin 42 → List Bool :=
  Function.update (X2 pM pF hashKeyLen eps (some k) q) 41 w

/-- After stage B. -/
noncomputable def X4 (k q w : List Bool) : Fin 42 → List Bool :=
  vB' pF.outLen (true :: k) (StreamCipher.dec1 w) ((Cq pM pF q).take pF.inLen)

/-- After the query phase. -/
noncomputable def X5 (k q w R : List Bool) : Fin 42 → List Bool :=
  Function.update (X4 pM pF k q w) 37 R

def D0 (s : Fin (nT (Hm hImpl)) → List Bool) : Prop :=
  ∃ q ko, InvK hashKeyLen ko ∧ s = G (Hm hImpl) q (lv [] (encS ko))
def D1 (s : Fin (nT (Hm hImpl)) → List Bool) : Prop :=
  ∃ q ko, InvK hashKeyLen ko ∧ s = G (Hm hImpl) q (X1 pM pF ko q)
def DM (s : Fin (nT (Hm hImpl)) → List Bool) : Prop :=
  ∃ q k, k.length = hashKeyLen ∧ s = G (Hm hImpl) q (X2 pM pF hashKeyLen eps (some k) q)
def D3 (s : Fin (nT (Hm hImpl)) → List Bool) : Prop :=
  ∃ q k w, k.length = hashKeyLen ∧ w.length ≤ (Hm hImpl).time ∧
    s = G (Hm hImpl) q (X3 pM pF hashKeyLen eps k q w)
noncomputable def D4 (s : Fin (nT (Hm hImpl)) → List Bool) : Prop :=
  ∃ q k w, k.length = hashKeyLen ∧ w.length ≤ (Hm hImpl).time ∧
    s = G (Hm hImpl) q (X4 pM pF k q w)
noncomputable def D5 (s : Fin (nT (Hm hImpl)) → List Bool) : Prop :=
  ∃ q k w R, k.length = hashKeyLen ∧ w.length ≤ (Hm hImpl).time ∧ R.length ≤ pF.outLen ∧
    s = G (Hm hImpl) q (X5 pM pF k q w R)
def DZ (s : Fin (nT (Hm hImpl)) → List Bool) : Prop :=
  ∃ q, s = G (Hm hImpl) q (X2 pM pF hashKeyLen eps none q)

theorem X2_29 (ko : Option (List Bool)) (q : List Bool) :
    X2 pM pF hashKeyLen eps ko q 29 = EtMM.flagW (decide (ko ≠ none)) := by
  rcases ko with _ | k <;> simp [X2, vE, encS]

theorem X2_none (q : List Bool) : X2 pM pF hashKeyLen eps none q = lv [] [] := by
  funext i
  simp only [X2, vE, encS, lv]
  by_cases h1 : i = 1
  · subst h1; simp
  · by_cases h2 : i = 2
    · subst h2; simp
    · simp [h1, h2, EtMM.flagW]

theorem X2_some_40 (k q : List Bool) :
    X2 pM pF hashKeyLen eps (some k) q 40 =
      encodeTuple [pwH pM pF hashKeyLen eps, k, (Cq pM pF q).drop pF.inLen] := by
  simp [X2, vE, encS]

theorem X2_blank (ko : Option (List Bool)) (q : List Bool) (j : Fin 42) (h2 : j ≠ 2) (h8 : j ≠ 8)
    (h29 : j ≠ 29) (h40 : j ≠ 40) : X2 pM pF hashKeyLen eps ko q j = [] := by
  simp [X2, vE, h2, h8, h29, h40]

theorem len_Cq (q : List Bool) : (Cq pM pF q).length ≤ LqE pM pF + 1 := by
  rw [Cq, List.length_take]; omega

/-! ### The phases -/

noncomputable def gT := takePhase (Op := Fin 1) (LqE pM pF) (eT (Hm hImpl))
noncomputable def gA := liftOps (ops' := 1) (viewPhase (Hm hImpl)
  (eA (Ne pM pF hashKeyLen eps hImpl) pF.inLen (pwH pM pF hashKeyLen eps)))
noncomputable def gM := liftOps (ops' := 1) (machPhase (Hm hImpl) (eB (Hm hImpl)))
noncomputable def gB := liftOps (ops' := 1) (viewPhase (Hm hImpl)
  (evB (Ne pM pF hashKeyLen eps hImpl) pF.outLen))
noncomputable def gQ := queryPhase (0 : Fin 1) (eQ (Hm hImpl))
noncomputable def gC := liftOps (ops' := 1) (viewPhase (Hm hImpl) (eC pF.outLen))
noncomputable def gZ := liftOps (ops' := 1) (viewPhase (Hm hImpl) (Prog.nop 2))

/-- **The evaluation routine.** -/
noncomputable def evMain :=
  ((gT pM pF hImpl).seq (gA pM pF hashKeyLen eps hImpl)).seq
    (MultiTapePTM.branch (eW (Hm hImpl) 29)
      ((((gM hImpl).seq (gB pM pF hashKeyLen eps hImpl)).seq (gQ hImpl)).seq (gC pF hImpl))
      (gZ hImpl))

theorem sgT : SRuns (gT pM pF hImpl) (takeTime (LqE pM pF)) (D0 hashKeyLen hImpl)
    (fun s => pure (Function.update s (eT (Hm hImpl) tOut)
      ((s (eT (Hm hImpl) tIn)).take (LqE pM pF + 1)))) :=
  (srunsTake (Op := Fin 1) _ _).mono le_rfl fun s ⟨q, ko, _, hs⟩ => by
    subst hs; rw [eT_out, eT_2]; simp [lv]

theorem sgA : SRuns (gA pM pF hashKeyLen eps hImpl)
    (Prog.timeBoundT (eA (Ne pM pF hashKeyLen eps hImpl) pF.inLen (pwH pM pF hashKeyLen eps))
      (ℓe pM pF hashKeyLen eps hImpl)) (D1 pM pF hashKeyLen hImpl)
    (fun s => ProbOracleComp.sample ((embedF (eW (Hm hImpl)) s) <$>
      Prog.denote (eA (Ne pM pF hashKeyLen eps hImpl) pF.inLen (pwH pM pF hashKeyLen eps))
        (fun i => s (eW (Hm hImpl) i)))) :=
  ((srunsView (Hm hImpl) _ (wf_of_lf _ (lf_eA _ _ _)) (ℓe pM pF hashKeyLen eps hImpl)).lift).mono
    le_rfl fun s ⟨q, ko, hk, hs⟩ => by
      subst hs; rw [G_comp]
      have h := Ne_ge pM pF hashKeyLen eps hImpl
      have := length_encS_le hk
      have := len_Cq pM pF q
      refine fits_upd (fits_lv (by simp)
        (show _ ≤ 4 * Ne pM pF hashKeyLen eps hImpl + 8 by omega)) 39 ?_
      show _ ≤ 4 * Ne pM pF hashKeyLen eps hImpl + 8
      omega

theorem sgM : SRuns (gM hImpl) (machTime (Hm hImpl)) (DM pM pF hashKeyLen eps hImpl)
    (fun s => ProbOracleComp.sample ((fun w => Function.update s (eB (Hm hImpl) (outW (Hm hImpl))) w) <$>
      (Hm hImpl).machine.run (ProbComp.uniform Bool) (fun o => o.elim0) (Hm hImpl).time
        (s (eB (Hm hImpl) (inW (Hm hImpl)))))) :=
  ((srunsMach (Hm hImpl) (eB (Hm hImpl))).lift).mono le_rfl fun s ⟨q, k, _, hs⟩ => by
    subst hs
    intro j hj
    by_cases hjo : j = outW (Hm hImpl)
    · subst hjo
      rw [eB_outW, G_eW, X2_blank pM pF hashKeyLen eps _ _ _ (by decide) (by decide) (by decide)
        (by decide)]
    · exact G_big q _ _ (by rw [eB_other _ j hj hjo]; omega)

theorem fits_X3 {k q w : List Bool} (hk : k.length = hashKeyLen) (hw : w.length ≤ (Hm hImpl).time) :
    Fits (X3 pM pF hashKeyLen eps k q w) (ℓe pM pF hashKeyLen eps hImpl) := by
  have h := Ne_ge pM pF hashKeyLen eps hImpl
  have hC := len_Cq pM pF q
  refine fits_upd ?_ 41 (show _ ≤ 4 * Ne pM pF hashKeyLen eps hImpl + 8 by omega)
  intro j
  show (X2 pM pF hashKeyLen eps (some k) q j).length ≤ 4 * Ne pM pF hashKeyLen eps hImpl + 8
  by_cases j2 : j = 2
  · subst j2; simp [X2, vE, encS, hk]; omega
  · by_cases j29 : j = 29
    · subst j29; rw [X2_29]; simp [EtMM.flagW]
    · by_cases j40 : j = 40
      · subst j40; rw [X2_some_40, len_enc3]
        simp only [List.length_drop]
        omega
      · by_cases j8 : j = 8
        · subst j8; simp [X2, vE, encS]
          have := List.length_take_le pF.inLen (Cq pM pF q)
          omega
        · rw [X2_blank pM pF hashKeyLen eps _ _ _ j2 j8 j29 j40]; simp

theorem sgB : SRuns (gB pM pF hashKeyLen eps hImpl)
    (Prog.timeBoundT (evB (Ne pM pF hashKeyLen eps hImpl) pF.outLen) (ℓe pM pF hashKeyLen eps hImpl))
    (D3 pM pF hashKeyLen eps hImpl)
    (fun s => ProbOracleComp.sample ((embedF (eW (Hm hImpl)) s) <$>
      Prog.denote (evB (Ne pM pF hashKeyLen eps hImpl) pF.outLen) (fun i => s (eW (Hm hImpl) i)))) :=
  ((srunsView (Hm hImpl) _ (wf_of_lf _ (lf_eB _ _)) (ℓe pM pF hashKeyLen eps hImpl)).lift).mono
    le_rfl fun s ⟨q, k, w, hk, hw, hs⟩ => by
      subst hs; rw [G_comp]; exact fits_X3 pM pF hashKeyLen eps hImpl hk hw

/-- The query sent to the host: `r` on view `36`'s frame. -/
def Qe (s : Fin (nT (Hm hImpl)) → List Bool) : List Bool := s (eW (Hm hImpl) 8)

theorem sgQ : SRuns (gQ hImpl) (queryTime (Ne pM pF hashKeyLen eps hImpl) pF.outLen)
    (D4 pM pF hashKeyLen hImpl)
    (fun s => (fun w => Function.update s (eQ (Hm hImpl) tOut) (w.take pF.outLen)) <$>
      ProbOracleComp.query ((0 : Fin 1), Qe hImpl s)) :=
  (srunsQuery (0 : Fin 1) (eQ (Hm hImpl)) pF.outLen (Ne pM pF hashKeyLen eps hImpl) (Qe hImpl)).mono
    le_rfl fun s ⟨q, k, w, _, hw, hs⟩ => by
      subst hs
      have h := Ne_ge pM pF hashKeyLen eps hImpl
      have hC := len_Cq pM pF q
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [eQ_in, G_eW, Qe, G_eW]; simp [X4, vB']
      · rw [Qe, G_eW]; simp only [X4, vB']; simp
        have := List.length_take_le pF.inLen (Cq pM pF q)
        omega
      · rw [eQ_out, G_eW]; simp [X4, vB']
      · rw [eQ_2, G_eW]; simp [X4, vB']

theorem fits_X5 {k q w R : List Bool} (hk : k.length = hashKeyLen) (hw : w.length ≤ (Hm hImpl).time)
    (hR : R.length ≤ pF.outLen) :
    Fits (X5 pM pF k q w R) (ℓe pM pF hashKeyLen eps hImpl) := by
  have h := Ne_ge pM pF hashKeyLen eps hImpl
  have hd := (length_dec1_le w).trans hw
  have hC := len_Cq pM pF q
  have ht := List.length_take_le pF.inLen (Cq pM pF q)
  refine fits_upd ?_ 37 (show _ ≤ 4 * Ne pM pF hashKeyLen eps hImpl + 8 by omega)
  intro j
  simp only [X4, vB', ℓe]
  split_ifs <;> simp [hk] <;> omega

theorem sgC : SRuns (gC pF hImpl) (Prog.timeBoundT (eC pF.outLen) (ℓe pM pF hashKeyLen eps hImpl))
    (D5 pM pF hashKeyLen hImpl)
    (fun s => ProbOracleComp.sample ((embedF (eW (Hm hImpl)) s) <$>
      Prog.denote (eC pF.outLen) (fun i => s (eW (Hm hImpl) i)))) :=
  ((srunsView (Hm hImpl) _ (wf_of_lf _ (lf_eC _)) (ℓe pM pF hashKeyLen eps hImpl)).lift).mono
    le_rfl fun s ⟨q, k, w, R, hk, hw, hR, hs⟩ => by
      subst hs; rw [G_comp]; exact fits_X5 pM pF hashKeyLen eps hImpl hk hw hR

theorem sgZ : SRuns (gZ hImpl) (Prog.timeBoundT (Prog.nop (2 : Fin 42)) (ℓe pM pF hashKeyLen eps hImpl))
    (DZ pM pF hashKeyLen eps hImpl)
    (fun s => ProbOracleComp.sample ((embedF (eW (Hm hImpl)) s) <$>
      Prog.denote (Prog.nop (2 : Fin 42)) (fun i => s (eW (Hm hImpl) i)))) :=
  ((srunsView (Hm hImpl) _ (wf_of_lf _ lf_nop2) (ℓe pM pF hashKeyLen eps hImpl)).lift).mono le_rfl
    fun s ⟨q, hs⟩ => by
      subst hs; rw [G_comp, X2_none]
      exact fits_lv (by simp) (by simp)

/-! ### The specification -/

theorem tgT {s a : Fin (nT (Hm hImpl)) → List Bool} (hs : D0 hashKeyLen hImpl s)
    (ha : Supp (Op := Fin 1) (pure (Function.update s (eT (Hm hImpl) tOut)
      ((s (eT (Hm hImpl) tIn)).take (LqE pM pF + 1)))) a) : D1 pM pF hashKeyLen hImpl a := by
  obtain ⟨q, ko, hk, rfl⟩ := hs
  rw [supp_pure ha, eT_out, eT_in, G_zero, update_G]
  exact ⟨q, ko, hk, rfl⟩

theorem run_X1 (q : List Bool) (ko : Option (List Bool)) (hk : InvK hashKeyLen ko) :
    run (eA (Ne pM pF hashKeyLen eps hImpl) pF.inLen (pwH pM pF hashKeyLen eps)) (X1 pM pF ko q) =
      X2 pM pF hashKeyLen eps ko q := by
  have h := Ne_ge pM pF hashKeyLen eps hImpl
  have := length_encS_le hk
  have := len_Cq pM pF q
  exact run_eA _ _ _ _ _ (by omega) (by omega)

theorem tgA {s a : Fin (nT (Hm hImpl)) → List Bool} (hs : D1 pM pF hashKeyLen hImpl s)
    (ha : Supp (Op := Fin 1) (ProbOracleComp.sample ((embedF (eW (Hm hImpl)) s) <$>
      Prog.denote (eA (Ne pM pF hashKeyLen eps hImpl) pF.inLen (pwH pM pF hashKeyLen eps))
        (fun i => s (eW (Hm hImpl) i)))) a) :
    (a (eW (Hm hImpl) 29) ≠ [] → DM pM pF hashKeyLen eps hImpl a) ∧
      (a (eW (Hm hImpl) 29) = [] → DZ pM pF hashKeyLen eps hImpl a) := by
  obtain ⟨q, ko, hk, rfl⟩ := hs
  rw [supp_view _ (cf_eA _ _ _) ha, run_X1 pM pF hashKeyLen eps hImpl q ko hk, G_eW, X2_29]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases ko with _ | k
    · simp [EtMM.flagW] at h
    · exact ⟨q, k, hk k rfl, rfl⟩
  · rcases ko with _ | k
    · exact ⟨q, rfl⟩
    · simp [EtMM.flagW] at h

theorem tgM {s a : Fin (nT (Hm hImpl)) → List Bool} (hs : DM pM pF hashKeyLen eps hImpl s)
    (ha : Supp (Op := Fin 1) (ProbOracleComp.sample
      ((fun w => Function.update s (eB (Hm hImpl) (outW (Hm hImpl))) w) <$>
      (Hm hImpl).machine.run (ProbComp.uniform Bool) (fun o => o.elim0) (Hm hImpl).time
        (s (eB (Hm hImpl) (inW (Hm hImpl)))))) a) : D3 pM pF hashKeyLen eps hImpl a := by
  obtain ⟨q, k, hk, rfl⟩ := hs
  have h := supp_sample ha
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at h
  obtain ⟨w, hw, rfl⟩ := h
  rw [eB_outW, update_G]
  exact ⟨q, k, w, hk, length_le_time_of_mem (Hm hImpl) _ w hw, rfl⟩

theorem run_X3 (k q w : List Bool) (hw : w.length ≤ (Hm hImpl).time) :
    run (evB (Ne pM pF hashKeyLen eps hImpl) pF.outLen) (X3 pM pF hashKeyLen eps k q w) =
      X4 pM pF k q w := by
  have h := Ne_ge pM pF hashKeyLen eps hImpl
  have hC := len_Cq pM pF q
  have ht : (List.take pF.inLen (Cq pM pF q)).length ≤ (Cq pM pF q).length := by
    simp [List.length_take]
  refine run_eB _ _ _ (true :: k) _ w ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega) (by omega)
  · simp [X3, X2_blank pM pF hashKeyLen eps _ _ (1 : Fin 42) (by decide) (by decide) (by decide)
      (by decide)]
  · simp [X3, X2, vE, encS]
  · simp [X3, X2, vE, encS, EtMM.flagW]
  · simp [X3, X2, vE, encS]
  · simp [X3, X2_blank pM pF hashKeyLen eps _ _ (24 : Fin 42) (by decide) (by decide) (by decide)
      (by decide)]
  · simp [X3, X2_blank pM pF hashKeyLen eps _ _ (11 : Fin 42) (by decide) (by decide) (by decide)
      (by decide)]
  · simp [X3, X2_blank pM pF hashKeyLen eps _ _ (13 : Fin 42) (by decide) (by decide) (by decide)
      (by decide)]
  · simp [X3, X2_blank pM pF hashKeyLen eps _ _ (36 : Fin 42) (by decide) (by decide) (by decide)
      (by decide)]
  · simp [X3, X2_blank pM pF hashKeyLen eps _ _ (3 : Fin 42) (by decide) (by decide) (by decide)
      (by decide)]
  · simp [X3]

theorem tgB {s a : Fin (nT (Hm hImpl)) → List Bool} (hs : D3 pM pF hashKeyLen eps hImpl s)
    (ha : Supp (Op := Fin 1) (ProbOracleComp.sample ((embedF (eW (Hm hImpl)) s) <$>
      Prog.denote (evB (Ne pM pF hashKeyLen eps hImpl) pF.outLen) (fun i => s (eW (Hm hImpl) i)))) a) :
    D4 pM pF hashKeyLen hImpl a := by
  obtain ⟨q, k, w, hk, hw, rfl⟩ := hs
  rw [supp_view _ (cf_eB _ _) ha, run_X3 pM pF hashKeyLen eps hImpl k q w hw]
  exact ⟨q, k, w, hk, hw, rfl⟩

theorem tgQ {s a : Fin (nT (Hm hImpl)) → List Bool} (hs : D4 pM pF hashKeyLen hImpl s)
    (ha : Supp ((fun w => Function.update s (eQ (Hm hImpl) tOut) (w.take pF.outLen)) <$>
      ProbOracleComp.query ((0 : Fin 1), Qe hImpl s)) a) : D5 pM pF hashKeyLen hImpl a := by
  obtain ⟨q, k, w, hk, hw, rfl⟩ := hs
  obtain ⟨r, -, rfl⟩ := supp_map ha
  rw [eQ_out, update_G]
  exact ⟨q, k, w, r.take pF.outLen, hk, hw, List.length_take_le _ _, rfl⟩

/-- The clock of the branch. -/
noncomputable def tgY : ℕ := machTime (Hm hImpl) +
  Prog.timeBoundT (evB (Ne pM pF hashKeyLen eps hImpl) pF.outLen) (ℓe pM pF hashKeyLen eps hImpl) +
  queryTime (Ne pM pF hashKeyLen eps hImpl) pF.outLen +
  Prog.timeBoundT (eC pF.outLen) (ℓe pM pF hashKeyLen eps hImpl) +
  Prog.timeBoundT (Prog.nop (2 : Fin 42)) (ℓe pM pF hashKeyLen eps hImpl)

/-- **The clock of the evaluation routine.** -/
noncomputable def tevMain : ℕ := takeTime (LqE pM pF) +
  Prog.timeBoundT (eA (Ne pM pF hashKeyLen eps hImpl) pF.inLen (pwH pM pF hashKeyLen eps))
    (ℓe pM pF hashKeyLen eps hImpl) + (tgY pM pF hashKeyLen eps hImpl + 1)

/-- The program of the evaluation routine. -/
noncomputable def Fev (s : Fin (nT (Hm hImpl)) → List Bool) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (nT (Hm hImpl)) → List Bool) :=
  (pure (Function.update s (eT (Hm hImpl) tOut) ((s (eT (Hm hImpl) tIn)).take (LqE pM pF + 1))) >>=
    fun s => ProbOracleComp.sample ((embedF (eW (Hm hImpl)) s) <$>
      Prog.denote (eA (Ne pM pF hashKeyLen eps hImpl) pF.inLen (pwH pM pF hashKeyLen eps))
        (fun i => s (eW (Hm hImpl) i)))) >>= fun s' =>
    if s' (eW (Hm hImpl) 29) = [] then
      ProbOracleComp.sample ((embedF (eW (Hm hImpl)) s') <$>
        Prog.denote (Prog.nop (2 : Fin 42)) (fun i => s' (eW (Hm hImpl) i)))
    else (((ProbOracleComp.sample ((fun w => Function.update s' (eB (Hm hImpl) (outW (Hm hImpl))) w) <$>
        (Hm hImpl).machine.run (ProbComp.uniform Bool) (fun o => o.elim0) (Hm hImpl).time
          (s' (eB (Hm hImpl) (inW (Hm hImpl)))))) >>= fun s =>
      ProbOracleComp.sample ((embedF (eW (Hm hImpl)) s) <$>
        Prog.denote (evB (Ne pM pF hashKeyLen eps hImpl) pF.outLen) (fun i => s (eW (Hm hImpl) i)))) >>=
          fun s =>
      (fun w => Function.update s (eQ (Hm hImpl) tOut) (w.take pF.outLen)) <$>
        ProbOracleComp.query ((0 : Fin 1), Qe hImpl s)) >>= fun s =>
      ProbOracleComp.sample ((embedF (eW (Hm hImpl)) s) <$>
        Prog.denote (eC pF.outLen) (fun i => s (eW (Hm hImpl) i)))

/-- **The specification of the evaluation routine.** -/
theorem sruns_evMain : SRuns (evMain pM pF hashKeyLen eps hImpl) (tevMain pM pF hashKeyLen eps hImpl)
    (D0 hashKeyLen hImpl) (Fev pM pF hashKeyLen eps hImpl) := by
  have hMB := (sgM pM pF hashKeyLen eps hImpl).seq (sgB pM pF hashKeyLen eps hImpl)
    fun s hs a ha => tgM pM pF hashKeyLen eps hImpl hs ha
  have hMBQ := hMB.seq (sgQ pM pF hashKeyLen eps hImpl) fun s hs a ha => by
    obtain ⟨a', h1, h2⟩ := supp_bind ha
    exact tgB pM pF hashKeyLen eps hImpl (tgM pM pF hashKeyLen eps hImpl hs h1) h2
  have hY := hMBQ.seq (sgC pM pF hashKeyLen eps hImpl) fun s hs a ha => by
    obtain ⟨a', h1, h2⟩ := supp_bind ha
    obtain ⟨a'', h3, h4⟩ := supp_bind h1
    exact tgQ pM pF hashKeyLen hImpl (tgB pM pF hashKeyLen eps hImpl
      (tgM pM pF hashKeyLen eps hImpl hs h3) h4) h2
  have hBr := SRuns.branch (eW (Hm hImpl) 29) (hY.mono (t' := tgY pM pF hashKeyLen eps hImpl)
      (by unfold tgY; omega) fun s h => h)
    ((sgZ pM pF hashKeyLen eps hImpl).mono (t' := tgY pM pF hashKeyLen eps hImpl)
      (by unfold tgY; omega) fun s h => h)
  have hTA := (sgT pM pF hashKeyLen hImpl).seq (sgA pM pF hashKeyLen eps hImpl)
    fun s hs a ha => tgT pM pF hashKeyLen hImpl hs ha
  exact hTA.seq hBr fun s hs a ha => by
    obtain ⟨a', h1, h2⟩ := supp_bind ha
    exact tgA pM pF hashKeyLen eps hImpl (tgT pM pF hashKeyLen hImpl hs h1) h2

/-! ### The law -/

/-- **The joint oracle of the evaluation channel**: with the key `k` drawn, the query `q` is read
as `r ++ m` (its prefix `C`), and the answer is `addTag m' (H(k, m)) (f(r))`. -/
noncomputable def ojE {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (q : List Bool)
    (ko : Option (List Bool)) (u : τ) : PMF (List Bool × (Option (List Bool) × τ)) :=
  match ko with
  | none => PMF.pure ([], (none, u))
  | some k => ((Hm hImpl).run (encodeTuple [pwH pM pF hashKeyLen eps, k,
      (Cq pM pF q).drop pF.inLen])).bind fun w =>
      (O' (0, (Cq pM pF q).take pF.inLen) u).map fun r =>
        (CarterWegman.addTag pF.outLen (StreamCipher.dec1 w) (r.1.take pF.outLen), (some k, r.2))

theorem X5_end (k q w R : List Bool) :
    run (eC pF.outLen) (X5 pM pF k q w R) =
      lv (CarterWegman.addTag pF.outLen (StreamCipher.dec1 w) R) (true :: k) := by
  refine run_eC _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [X5, X4, vB']

theorem law_evMain {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (q : List Bool) (ko : Option (List Bool)) (hk : InvK hashKeyLen ko) (u : τ) :
    ProbOracleComp.runWith O' (Fev pM pF hashKeyLen eps hImpl (G (Hm hImpl) q (lv [] (encS ko)))) u =
      (ojE pM pF hashKeyLen eps hImpl O' q ko u).map
        fun r => (G (Hm hImpl) q (lv r.1 (encS r.2.1)), r.2.2) := by
  unfold Fev
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
  rw [eT_out, eT_in, G_zero, update_G, show Function.update (lv [] (encS ko)) 39
    (q.take (LqE pM pF + 1)) = X1 pM pF ko q from rfl, ProbOracleComp.runWith_sample,
    eval_viewCF _ (cf_eA _ _ _), run_X1 pM pF hashKeyLen eps hImpl q ko hk, PMF.pure_map,
    PMF.pure_bind]
  dsimp only
  simp only [G_eW (Mc := Hm hImpl) q _ 29, X2_29]
  rcases ko with _ | k
  · rw [if_pos (by simp [EtMM.flagW]), ProbOracleComp.runWith_sample, eval_viewCF _ cf_nop2,
      run_nop, X2_none, PMF.pure_map]
    simp [ojE, encS]
  · rw [if_neg (by simp [EtMM.flagW])]
    have h40 : G (Hm hImpl) q (X2 pM pF hashKeyLen eps (some k) q) (eB (Hm hImpl) (inW (Hm hImpl))) =
        encodeTuple [pwH pM pF hashKeyLen eps, k, (Cq pM pF q).drop pF.inLen] := by
      rw [eB_inW, G_eW, X2_some_40]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.map_bind]
    rw [h40, ProbComp.eval_map,
      show ProbComp.eval ((Hm hImpl).machine.run (ProbComp.uniform Bool) (fun o => o.elim0)
        (Hm hImpl).time (encodeTuple [pwH pM pF hashKeyLen eps, k, (Cq pM pF q).drop pF.inLen])) =
        (Hm hImpl).run (encodeTuple [pwH pM pF hashKeyLen eps, k, (Cq pM pF q).drop pF.inLen]) from rfl]
    simp only [ojE, PMF.bind_map, PMF.map_bind, PMF.map_comp]
    rw [PMF.bind_bind, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun w hw => ?_
    have hwl := length_le_time_of_mem (Hm hImpl) _ w hw
    simp only [Function.comp_apply]
    rw [eB_outW, update_G, show Function.update (X2 pM pF hashKeyLen eps (some k) q) 41 w =
      X3 pM pF hashKeyLen eps k q w from rfl,
      eval_viewCF _ (cf_eB _ _), run_X3 pM pF hashKeyLen eps hImpl k q w hwl, PMF.pure_map,
      PMF.pure_bind]
    rw [show Qe hImpl (G (Hm hImpl) q (X4 pM pF k q w)) = (Cq pM pF q).take pF.inLen by
      simp [Qe, X4, vB']]
    rw [PMF.bind_map]
    conv_rhs => rw [← PMF.bind_pure_comp]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id]
    rw [eQ_out, update_G, show Function.update (X4 pM pF k q w) 37 (r.1.take pF.outLen) =
      X5 pM pF k q w (r.1.take pF.outLen) from rfl,
      eval_viewCF _ (cf_eC _), X5_end, PMF.pure_map]
    rfl

end EParams

end Foundations.CWR
