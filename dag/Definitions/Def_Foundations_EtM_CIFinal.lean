import Definitions.Def_Foundations_EtM_CIMain

/-!
# `B_mac` as an explicit machine with the reduction law

`sruns_ciMain` (the specification of the main routine), `law_ciMain` (its law: the emulated
challenger `EtM.ciEmu` with `E(k_e, ·)`), and **`ciReductionLaw_machCI`**: the machine
`machCI A = fwdMachine Hf (Fetch.fetch A) [] Q L` has the law `EtM.CIReductionLaw` of
Theorem 9.2.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.EtMR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM

section CISpec

variable (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig) (mac : Impl MAC.sig)

theorem tcT {s a : Fin (nT (Em e)) → List Bool} (hs : C0 pE e s)
    (ha : Supp (Op := Fin 1) (pure (Function.update s (eT (Em e) tOut)
      ((s (eT (Em e) tIn)).take (LcE pE + 1)))) a) : C1 pE e a := by
  obtain ⟨q, ko, hk, rfl⟩ := hs
  rw [supp_pure ha, eT_out, eT_in, G_zero, update_G]
  exact ⟨q, ko, hk, rfl⟩

theorem run_W1 (q : List Bool) (ko : Option (List Bool)) (hk : InvK pE.keyLen ko) :
    run (ciA (Ni pE e mac) (Cipher.paramsWord pE) (lsE pE)) (W1 pE ko q) = W2 pE ko q := by
  have h := Ni_ge pE e mac
  have := length_encS_le hk
  exact run_ciA _ _ pE.msgLens _ _ (by rw [List.length_take]; omega) (by omega)

theorem tcA {s a : Fin (nT (Em e)) → List Bool} (hs : C1 pE e s)
    (ha : Supp (Op := Fin 1) (ProbOracleComp.sample ((embedF (eW (Em e)) s) <$>
      Prog.denote (ciA (Ni pE e mac) (Cipher.paramsWord pE) (lsE pE))
        (fun i => s (eW (Em e) i)))) a) :
    (a (eW (Em e) 29) ≠ [] → CM pE e a) ∧ (a (eW (Em e) 29) = [] → CZ pE e a) := by
  obtain ⟨q, ko, hk, rfl⟩ := hs
  rw [supp_view _ (cf_ciA _ _ _) ha, run_W1 pE e mac q ko hk, G_eW, W2_29]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hg : (okC pE q && decide (ko ≠ none)) = true := by
      by_contra hc; apply h; simp only [Bool.not_eq_true] at hc; rw [hc]; rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.mp hg.2
    exact ⟨q, k, hk k rfl, hg.1, rfl⟩
  · refine ⟨q, ko, hk, ?_, rfl⟩
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    rw [hc] at h
    simp [EtMM.flagW] at h

theorem tcM {s a : Fin (nT (Em e)) → List Bool} (hs : CM pE e s)
    (ha : Supp (Op := Fin 1) (ProbOracleComp.sample
      ((fun w => Function.update s (eB (Em e) (outW (Em e))) w) <$>
      (Em e).machine.run (ProbComp.uniform Bool) (fun o => o.elim0) (Em e).time
        (s (eB (Em e) (inW (Em e)))))) a) : C3 pE e a := by
  obtain ⟨q, k, hk, hq, rfl⟩ := hs
  have h := supp_sample ha
  rw [ProbComp.eval_map, PMF.mem_support_map_iff] at h
  obtain ⟨w, hw, rfl⟩ := h
  rw [eB_outW, update_G]
  exact ⟨q, k, w, hk, hq, length_le_time_of_mem (Em e) _ w hw, rfl⟩

theorem run_W3 (k q w : List Bool) (hq : okC pE q = true) (hw : w.length ≤ (Em e).time) :
    run (ciB (Ni pE e mac) (limS mac)) (W3 pE k q w) = W4 mac k w := by
  have h := Ni_ge pE e mac
  have hg : gC pE.msgLens (true :: k) (q.take (LcE pE + 1)) = true := by
    have := gC_V pE (some k) q; simp only [encS] at this; rw [this, hq]; rfl
  refine run_ciB _ _ _ (true :: k) w ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · simp [W3, W2_blank pE _ _ (1 : Fin 42) (by decide) (by decide) (by decide)]
  · simp [W3, W2, vC, encS]
  · simp [W3, W2, vC, encS, hg, EtMM.flagW]
  · simp [W3, W2_blank pE _ _ (8 : Fin 42) (by decide) (by decide) (by decide)]
  · simp [W3, W2_blank pE _ _ (11 : Fin 42) (by decide) (by decide) (by decide)]
  · simp [W3, W2_blank pE _ _ (13 : Fin 42) (by decide) (by decide) (by decide)]
  · simp [W3, W2_blank pE _ _ (36 : Fin 42) (by decide) (by decide) (by decide)]
  · simp [W3, W2_blank pE _ _ (3 : Fin 42) (by decide) (by decide) (by decide)]
  · simp [W3]

theorem tcB {s a : Fin (nT (Em e)) → List Bool} (hs : C3 pE e s)
    (ha : Supp (Op := Fin 1) (ProbOracleComp.sample ((embedF (eW (Em e)) s) <$>
      Prog.denote (ciB (Ni pE e mac) (limS mac)) (fun i => s (eW (Em e) i)))) a) :
    C4 pE e mac a := by
  obtain ⟨q, k, w, hk, hq, hw, rfl⟩ := hs
  rw [supp_view _ (cf_ciB _ _) ha, run_W3 pE e mac k q w hq hw]
  exact ⟨q, k, w, hk, hq, hw, rfl⟩

theorem tcQ {s a : Fin (nT (Em e)) → List Bool} (hs : C4 pE e mac s)
    (ha : Supp ((fun w => Function.update s (eQ (Em e) tOut) (w.take (limS mac))) <$>
      ProbOracleComp.query ((0 : Fin 1), Qc e s)) a) : C5 pE e mac a := by
  obtain ⟨q, k, w, hk, hq, hw, rfl⟩ := hs
  obtain ⟨r, -, rfl⟩ := supp_map ha
  rw [eQ_out, update_G]
  exact ⟨q, k, w, r.take (limS mac), hk, hq, hw, List.length_take_le _ _, rfl⟩

/-- The clock of the branch. -/
noncomputable def tcY : ℕ := machTime (Em e) +
  Prog.timeBoundT (ciB (Ni pE e mac) (limS mac)) (ℓi pE e mac) +
  queryTime (Em e).time (limS mac) + Prog.timeBoundT (ciC (Ni pE e mac)) (ℓi pE e mac) +
  Prog.timeBoundT (Prog.nop (2 : Fin 42)) (ℓi pE e mac)

/-- **The clock of the main routine of `B_mac`.** -/
noncomputable def tciMain : ℕ := takeTime (LcE pE) +
  Prog.timeBoundT (ciA (Ni pE e mac) (Cipher.paramsWord pE) (lsE pE)) (ℓi pE e mac) +
  (tcY pE e mac + 1)

/-- The program of the main routine of `B_mac`. -/
noncomputable def Fci (s : Fin (nT (Em e)) → List Bool) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (nT (Em e)) → List Bool) :=
  (pure (Function.update s (eT (Em e) tOut) ((s (eT (Em e) tIn)).take (LcE pE + 1))) >>=
    fun s => ProbOracleComp.sample ((embedF (eW (Em e)) s) <$>
      Prog.denote (ciA (Ni pE e mac) (Cipher.paramsWord pE) (lsE pE))
        (fun i => s (eW (Em e) i)))) >>= fun s' =>
    if s' (eW (Em e) 29) = [] then
      ProbOracleComp.sample ((embedF (eW (Em e)) s') <$>
        Prog.denote (Prog.nop (2 : Fin 42)) (fun i => s' (eW (Em e) i)))
    else (((ProbOracleComp.sample ((fun w => Function.update s' (eB (Em e) (outW (Em e))) w) <$>
        (Em e).machine.run (ProbComp.uniform Bool) (fun o => o.elim0) (Em e).time
          (s' (eB (Em e) (inW (Em e)))))) >>= fun s =>
      ProbOracleComp.sample ((embedF (eW (Em e)) s) <$>
        Prog.denote (ciB (Ni pE e mac) (limS mac)) (fun i => s (eW (Em e) i)))) >>= fun s =>
      (fun w => Function.update s (eQ (Em e) tOut) (w.take (limS mac))) <$>
        ProbOracleComp.query ((0 : Fin 1), Qc e s)) >>= fun s =>
      ProbOracleComp.sample ((embedF (eW (Em e)) s) <$>
        Prog.denote (ciC (Ni pE e mac)) (fun i => s (eW (Em e) i)))

/-- **The specification of the main routine of `B_mac`.** -/
theorem sruns_ciMain : SRuns (ciMain pE e mac) (tciMain pE e mac) (C0 pE e) (Fci pE e mac) := by
  have hMB := (srcM pE e).seq (srcB pE e mac) fun s hs a ha => tcM pE e hs ha
  have hMBQ := hMB.seq (srcQ pE e mac) fun s hs a ha => by
    obtain ⟨a', h1, h2⟩ := supp_bind ha
    exact tcB pE e mac (tcM pE e hs h1) h2
  have hY := hMBQ.seq (srcC pE e mac) fun s hs a ha => by
    obtain ⟨a', h1, h2⟩ := supp_bind ha
    obtain ⟨a'', h3, h4⟩ := supp_bind h1
    exact tcQ pE e mac (tcB pE e mac (tcM pE e hs h3) h4) h2
  have hBr := SRuns.branch (eW (Em e) 29) (hY.mono (t' := tcY pE e mac)
      (by unfold tcY; omega) fun s h => h)
    ((srcZ pE e mac).mono (t' := tcY pE e mac) (by unfold tcY; omega) fun s h => h)
  have hTA := (srcT pE e).seq (srcA pE e mac) fun s hs a ha => tcT pE e hs ha
  exact hTA.seq hBr fun s hs a ha => by
    obtain ⟨a', h1, h2⟩ := supp_bind ha
    exact tcA pE e mac (tcT pE e hs h1) h2

end CISpec

/-! ### The law of the main routine of `B_mac` -/

section CILaw

variable (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig)
  (mac : Impl MAC.sig)

theorem enc_eq (k m : List Bool) :
    Cipher.enc pE e k m =
      ((Em e).run (encodeTuple [Cipher.paramsWord pE, k, m])).map StreamCipher.dec1 :=
  Glue.out1_eq_map e Cipher.Alg.enc rfl _ _

/-- **The joint oracle of `B_mac` on channel `0`**: with the key `k` drawn, the emulated
challenger `ciEmu` with `E(k, ·)`; before, the empty word. -/
noncomputable def ojc0 {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) (q : List Bool)
    (ko : Option (List Bool)) (u : τ) : PMF (List Bool × (Option (List Bool) × τ)) :=
  match ko with
  | none => PMF.pure ([], (none, u))
  | some k => (EtM.ciEmu (EtM.params secBits pE pM) (Cipher.enc pE e k) O' (0, q) u).map
      fun r => (r.1, (some k, r.2))

theorem W2_false (ko : Option (List Bool)) (q : List Bool)
    (h : (okC pE q && decide (ko ≠ none)) = false) : W2 pE ko q = lv [] (encS ko) := by
  funext i
  simp only [W2, vC, gC_V, h, lv]
  by_cases h1 : i = 1
  · subst h1; simp
  · by_cases h2 : i = 2
    · subst h2; simp
    · simp [h1, h2, EtMM.flagW]

theorem W5_end (k w R : List Bool) (hw : w.length ≤ (Em e).time) (hR : R.length ≤ limS mac) :
    run (ciC (Ni pE e mac)) (W5 mac k w R) = lv (encodeTuple [StreamCipher.dec1 w, R]) (true :: k) := by
  have h := Ni_ge pE e mac
  have hd := (length_dec1_le w).trans hw
  refine run_ciC _ _ _ _ _ ?_ ?_ ?_ ?_ (by omega) (by omega)
  · simp [W5, W4, vB]
  · simp [W5, W4, vB]
  · simp [W5, W4, vB]
  · simp [W5]

theorem law_ciMain {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (hO' : ∀ q u, ∀ r ∈ (O' q u).support, r.1.length ≤ limS mac)
    (q : List Bool) (ko : Option (List Bool)) (hk : InvK pE.keyLen ko) (u : τ) :
    ProbOracleComp.runWith O' (Fci pE e mac (G (Em e) q (lv [] (encS ko)))) u =
      (ojc0 secBits pE pM e O' q ko u).map
        fun r => (G (Em e) q (lv r.1 (encS r.2.1)), r.2.2) := by
  unfold Fci
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
  rw [eT_out, eT_in, G_zero, update_G, show Function.update (lv [] (encS ko)) 39
    (q.take (LcE pE + 1)) = W1 pE ko q from rfl, ProbOracleComp.runWith_sample,
    eval_viewCF _ (cf_ciA _ _ _), run_W1 pE e mac q ko hk, PMF.pure_map, PMF.pure_bind]
  dsimp only
  simp only [G_eW (Mc := Em e) q _ 29, W2_29]
  by_cases hg : (okC pE q && decide (ko ≠ none)) = true
  · rw [if_neg (by rw [hg]; simp [EtMM.flagW])]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨hq, hko⟩ := hg
    obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.mp hko
    have hkl : k.length = pE.keyLen := hk k rfl
    have h40 : G (Em e) q (W2 pE (some k) q) (eB (Em e) (inW (Em e))) =
        encodeTuple [Cipher.paramsWord pE, k, q] := by
      rw [eB_inW, G_eW, W2_some_40 pE k q hq]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.map_bind]
    rw [h40, ProbComp.eval_map,
      show ProbComp.eval ((Em e).machine.run (ProbComp.uniform Bool) (fun o => o.elim0)
        (Em e).time (encodeTuple [Cipher.paramsWord pE, k, q])) =
        (Em e).run (encodeTuple [Cipher.paramsWord pE, k, q]) from rfl]
    have hv : Cipher.IsMsg (EtM.params secBits pE pM) q := by
      unfold okC at hq; exact of_decide_eq_true hq
    simp only [ojc0, EtM.ciEmu, hv, if_true, enc_eq, PMF.bind_map, PMF.map_bind, PMF.map_comp]
    rw [PMF.bind_bind, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun w hw => ?_
    have hwl := length_le_time_of_mem (Em e) _ w hw
    simp only [Function.comp_apply]
    rw [eB_outW, update_G, show Function.update (W2 pE (some k) q) 41 w = W3 pE k q w from rfl,
      eval_viewCF _ (cf_ciB _ _), run_W3 pE e mac k q w hq hwl, PMF.pure_map, PMF.pure_bind]
    rw [show Qc e (G (Em e) q (W4 mac k w)) = StreamCipher.dec1 w by simp [Qc, W4, vB]]
    rw [PMF.bind_map, PMF.map_comp, ← PMF.bind_pure_comp]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hR : r.1.take (limS mac) = r.1 := List.take_of_length_le (hO' _ _ r hr)
    have hRl : r.1.length ≤ limS mac := hO' _ _ r hr
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, hR]
    rw [eQ_out, update_G, show Function.update (W4 mac k w) 37 r.1 = W5 mac k w r.1 from rfl,
      eval_viewCF _ (cf_ciC _), W5_end pE e mac k w r.1 hwl hRl, PMF.pure_map]
    rfl
  · have hg0 : (okC pE q && decide (ko ≠ none)) = false := by simpa using hg
    rw [if_pos (by rw [hg0]; rfl), ProbOracleComp.runWith_sample, eval_viewCF _ cf_nop2, run_nop,
      W2_false pE ko q hg0, PMF.pure_map]
    rcases ko with _ | k
    · simp [ojc0, PMF.pure_map, encS]
    · have hq : okC pE q = false := by simpa using hg0
      have h' : ¬ Cipher.IsMsg (EtM.params secBits pE pM) q := by
        unfold okC at hq; exact of_decide_eq_false hq
      simp [ojc0, EtM.ciEmu, h', encS]

end CILaw

/-! ### `B_mac` -/

section CIRedM

variable (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig)
  (mac : Impl MAC.sig)

/-- **The forwarding routines** of `B_mac`. -/
noncomputable def HfI : Fin 2 → Relay.FwdRoutine (42 + mTapes (Em e) + 3) 1 := fun o =>
  if o = 0 then fwdF (ciMain pE e mac) (tciMain pE e mac)
  else fwdF (fetchR (Em e) pE.keyLen (w0 secBits pE pM)) (tF pE.keyLen (w0 secBits pE pM))

/-- **The joint oracle** of `B_mac`. -/
noncomputable def OjI {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) :
    Fin 2 × List Bool → StateT (Option (List Bool) × τ) PMF (List Bool) := fun qq st =>
  if qq.1 = 0 then ojc0 secBits pE pM e O' qq.2 st.1 st.2
  else oj1 pE.keyLen (w0 secBits pE pM) st.1 st.2

/-- The bound of the answers. -/
def LI : ℕ := (w0 secBits pE pM).length + 2 * (Em e).time + 2 * limS mac + 2

/-- The bound of the clocks. -/
noncomputable def QI : ℕ := tciMain pE e mac + tF pE.keyLen (w0 secBits pE pM)

/-- **`B_mac`.** -/
noncomputable def machCI (A : Machine 1) : Machine 1 :=
  InlineFwd.fwdMachine (HfI secBits pE pM e mac) (Fetch.fetch A) [] (QI secBits pE pM e mac)
    (LI secBits pE pM e mac)

theorem hQ_I (o : Fin 2) : (HfI secBits pE pM e mac o).time ≤ QI secBits pE pM e mac := by
  unfold HfI QI
  split_ifs <;> simp [fwdF]

theorem hH_I {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (hO' : ∀ q u, ∀ r ∈ (O' q u).support, r.1.length ≤ limS mac) (o : Fin 2) (b : List Bool)
    (s : Option (List Bool)) (hs : InvK pE.keyLen s) :
    Relay.FwdRuns O' (HfI secBits pE pM e mac o) (Inline.layout b [] (encS s))
      (fun t => (OjI secBits pE pM e O' (o, b) (s, t)).map
        fun r => (Inline.layout b r.1 (encS r.2.1), r.2.2)) := by
  rw [layout_G (Mc := Em e)]
  simp only [layout_G (Mc := Em e)]
  by_cases ho : o = 0
  · subst ho
    have h := fwdRuns_of_sruns O' _ _ (sruns_ciMain pE e mac) _ ⟨b, s, hs, rfl⟩
    have e1 : (fun u => ProbOracleComp.runWith O' (Fci pE e mac (G (Em e) b (lv [] (encS s)))) u) =
        fun t => (OjI secBits pE pM e O' (0, b) (s, t)).map
          fun r => (G (Em e) b (lv r.1 (encS r.2.1)), r.2.2) := by
      funext t
      exact law_ciMain secBits pE pM e mac O' hO' b s hs t
    rw [e1] at h
    simpa [HfI] using h
  · have h := fwdRuns_of_sruns O' _ _ (srF (Em e) pE.keyLen (w0 secBits pE pM)) _ ⟨b, s, hs, rfl⟩
    have e1 : (fun u => ProbOracleComp.runWith O' (ProbOracleComp.sample
        ((embedF (eW (Em e)) (G (Em e) b (lv [] (encS s)))) <$>
        Prog.denote (fetchP pE.keyLen (w0 secBits pE pM))
          (fun i => G (Em e) b (lv [] (encS s)) (eW (Em e) i)))) u) =
        fun t => (OjI secBits pE pM e O' (o, b) (s, t)).map
          fun r => (G (Em e) b (lv r.1 (encS r.2.1)), r.2.2) := by
      funext t
      rw [law_fetch _ _ _ O' b s hs t]
      simp [OjI, ho]
    rw [e1] at h
    simpa [HfI, ho] using h

theorem hInv_I {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (hO' : ∀ q u, ∀ r ∈ (O' q u).support, r.1.length ≤ limS mac) (o : Fin 2) (b : List Bool)
    (s : Option (List Bool)) (t : τ) (hs : InvK pE.keyLen s) :
    ∀ r ∈ (OjI secBits pE pM e O' (o, b) (s, t)).support,
      InvK pE.keyLen r.2.1 ∧ r.1.length ≤ LI secBits pE pM e mac := by
  intro r hr
  unfold LI
  by_cases ho : o = 0
  · simp only [OjI, ho, if_true] at hr
    rcases s with _ | k
    · simp only [ojc0, PMF.mem_support_pure_iff] at hr
      rw [hr]
      refine ⟨fun k' h => by simp at h, ?_⟩
      simp
    · simp only [ojc0, EtM.ciEmu, PMF.mem_support_map_iff] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      refine ⟨hs, ?_⟩
      split_ifs at hr' with hv
      · obtain ⟨c, hc, hr'⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr'
        obtain ⟨tg, htg, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr'
        have h1 := ElGamalR.length_enc_le pE e k _ c hc
        have h2 := hO' _ _ tg htg
        simp only [ElGamalR.TE] at h1
        rw [len_pair]
        simp only [Em]
        omega
      · rw [PMF.mem_support_pure_iff] at hr'; subst hr'; simp
  · simp only [OjI, ho, if_false] at hr
    rcases s with _ | k
    · simp only [oj1, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨k, hk, rfl⟩ := hr
      exact ⟨fun k' h => by cases h; exact BitString.length_of_mem_support_uniformList hk,
        by simp; omega⟩
    · simp only [oj1, PMF.mem_support_pure_iff] at hr; subst hr
      exact ⟨hs, by simp; omega⟩

theorem signOracle_le (km : List Bool) :
    ∀ q u, ∀ r ∈ (MAC.signOracle pM mac km q u).support, r.1.length ≤ limS mac := by
  intro q u r hr
  unfold MAC.signOracle at hr
  split_ifs at hr
  · obtain ⟨t, ht, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
    exact EtM.tagLe pM mac km _ t ht
  · rw [PMF.mem_support_pure_iff] at hr; subst hr; simp

/-- **`B_mac` has the reduction law of Theorem 9.2.** -/
theorem ciReductionLaw_machCI (A : Machine 1) :
    EtM.CIReductionLaw secBits pE pM e mac A (machCI secBits pE pM e mac A) := by
  intro km hkm
  set O' := MAC.signOracle pM mac km
  have hO' := signOracle_le pM mac km
  unfold machCI
  rw [InlineFwd.runWith_fwdMachine (HfI secBits pE pM e mac) (Fetch.fetch A) [] _ _ O' encS
    (InvK pE.keyLen) (OjI secBits pE pM e O') (hQ_I secBits pE pM e mac)
    (fun o b' s _ hs => hH_I secBits pE pM e mac O' hO' o b' s hs)
    (fun o b' s t _ hs => hInv_I secBits pE pM e mac O' hO' o b' s t hs) none
    (fun _ h => by cases h) rfl, Fetch.runWith_fetch]
  simp only [OjI, show (1 : Fin 2) ≠ 0 by decide, if_false, oj1, PMF.bind_bind, PMF.pure_bind,
    PMF.map_bind]
  refine congrArg _ (funext fun k => ?_)
  have hst := Relay.runWith_stateMap
    (EtM.ciEmu (EtM.params secBits pE pM) (Cipher.enc pE e k) O')
    (fun q => OjI secBits pE pM e O' (q.1.castSucc, q.2)) (fun u => (some k, u))
    (fun q u => by
      have hq0 : q.1.castSucc = (0 : Fin 2) := by
        have : q.1 = 0 := Subsingleton.elim _ _
        rw [this]; rfl
      have hq : ((0 : Fin 1), q.2) = q := by
        have : q.1 = 0 := Subsingleton.elim _ _
        rw [← this]
      simp only [OjI, hq0, if_true, ojc0, hq])
    (A.machine.runOracle A.time (w0 secBits pE pM)) []
  unfold Machine.runWith
  rw [hst, PMF.map_comp]
  exact PMF.map_id _

end CIRedM

end Foundations.EtMR
