import Definitions.Def_Foundations_CBC_RedProgs

/-!
# The handler routine of the CBC reduction (Theorem 5.4) as a composition of phases

The block-cipher adversary `B_b` of `Foundations.CBC.reduction_exists` answers each query
`(m₀, m₁)` of the CPA adversary `A` by one forwarding routine on the layout of the counter-mode
reduction (`Def_Foundations_CTR_RedMain`, whose prefix phase, stage A and query phase are reused):

1. `takePhase`: the first `Lq + 1` bits of the query onto view `39`;
2. stage A (`EtMR.stA`): parse a pair of messages of equal valid lengths; flag view `29`;
3. branch on the flag; if raised:
   * stage B (`CBCR.stB`): keep `m_b`, draw the IV `c₀ ←R {0,1}^n`;
   * `ℓ` **rounds** (`CTRR.repM`): if the remaining message is not blank, query the host's channel
     at `m_b[j] ⊕ c_j` (`prepP`, `queryPhase`); the answer is `c_{j+1}`, appended to the
     ciphertext (`postP`);
   * the answer `c₀ ‖ … ‖ c_v` (`finP`);
   otherwise the empty answer.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Foundations.CBCR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.CTRR

/-! ### The parameters and the phases -/

section Params

variable (p : Cipher.Params) (b : Bool) (n ℓ : ℕ)

/-- The phases. -/
noncomputable def mB := liftOps (ops' := 1) (viewPhase Mc0 (stB b n (CTRR.Nc p n n)))
noncomputable def mP := liftOps (ops' := 1) (viewPhase Mc0 (prepP n (CTRR.Nc p n n)))
noncomputable def mPo := liftOps (ops' := 1) (viewPhase Mc0 (postP n))
noncomputable def mF := liftOps (ops' := 1) (viewPhase Mc0 finP)

/-- **One round**: prepare; if a query was prepared, query and chain; otherwise nothing. -/
noncomputable def roundM :=
  (mP p n).seq (MultiTapePTM.branch (eW Mc0 28) (CTRR.mQ.seq (mPo n)) mN)

/-- **The handler routine** of `B_b`. -/
noncomputable def mainM :=
  ((CTRR.mT p).seq (CTRR.mA p n n)).seq (MultiTapePTM.branch (eW Mc0 29)
    (((mB p b n).seq (repM (roundM p n) mN ℓ)).seq mF) mN)

end Params

/-! ### The invariant of the rounds -/

section Inv

variable (p : Cipher.Params) (n : ℕ)

/-- The invariant of the round views: the message is short, the chaining value has at most `n`
bits, the remaining message is a whole number of blocks, and the ciphertext so far and the
remaining message together are at most `n` bits longer than the message. -/
def InvR (msg rem c pad : List Bool) : Prop :=
  msg.length ≤ maxL p.msgLens ∧ c.length ≤ n ∧ (∃ r, rem.length = r * n) ∧
    pad.length + rem.length ≤ n + msg.length

/-- Before a round. -/
def PR (s : Fin (nT Mc0) → List Bool) : Prop :=
  ∃ q msg rem c pad, InvR p n msg rem c pad ∧ s = G Mc0 q (VR msg rem c pad)

/-- Before the query. -/
def PQ (s : Fin (nT Mc0) → List Bool) : Prop :=
  ∃ q msg rem c pad, InvR p n msg rem c pad ∧ rem ≠ [] ∧ s = G Mc0 q (VP n msg rem c pad)

/-- Before the end of the round. -/
def PPo (s : Fin (nT Mc0) → List Bool) : Prop :=
  ∃ q msg rem c pad a, InvR p n msg rem c pad ∧ rem ≠ [] ∧ a.length ≤ n ∧
    s = G Mc0 q (Function.update (VP n msg rem c pad) 37 a)

theorem fits_VR {msg rem c pad : List Bool} (h : InvR p n msg rem c pad) :
    Fits (VR msg rem c pad) (ℓg p n n) := by
  obtain ⟨h1, h2, -, h4⟩ := h
  have := maxL_le_Lq p
  have hc := CTRR.Nc_ge p n n
  intro i
  simp only [ℓg, CTRR.Nf]
  rw [VR_apply]
  split_ifs <;> (try simp) <;> omega

theorem fits_VP {msg rem c pad : List Bool} (h : InvR p n msg rem c pad) :
    Fits (VP n msg rem c pad) (ℓg p n n) := by
  have hc := CTRR.Nc_ge p n n
  refine fits_upd (fits_upd (fits_VR p n h) 36 ?_) 28 (by simp [ℓg, CTRR.Nf])
  have := length_qW n rem c
  simp [ℓg, CTRR.Nf]; omega

theorem fits_VQ {msg rem c pad a : List Bool} (h : InvR p n msg rem c pad)
    (ha : a.length ≤ n) : Fits (Function.update (VP n msg rem c pad) 37 a) (ℓg p n n) := by
  have hc := CTRR.Nc_ge p n n
  exact fits_upd (fits_VP p n h) 37 (by simp [ℓg, CTRR.Nf]; omega)

theorem invR_post {msg rem c pad a : List Bool} (h : InvR p n msg rem c pad) (hrem : rem ≠ [])
    (ha : a.length ≤ n) : InvR p n msg (rem.drop n) a (pad ++ a.take n) := by
  obtain ⟨h1, h2, ⟨r, hr⟩, h4⟩ := h
  have hr1 : 1 ≤ r := by
    rcases r with _ | r
    · simp at hr; exact absurd hr hrem
    · omega
  have hmr : n ≤ rem.length := by rw [hr]; nlinarith
  refine ⟨h1, ha, ⟨r - 1, ?_⟩, ?_⟩
  · rw [List.length_drop, hr, Nat.sub_mul, one_mul]
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega

end Inv

/-! ### The specification of a round -/

section Round

variable (p : Cipher.Params) (n : ℕ)

/-- The query of a round: the next message block (view `31`) xored with the chaining value
(view `33`). -/
noncomputable def Qc (s : Fin (nT Mc0) → List Bool) : List Bool := qW n (s (eW Mc0 31)) (s (eW Mc0 33))

/-- The program of the query phase. -/
noncomputable def qF (s : Fin (nT Mc0) → List Bool) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (nT Mc0) → List Bool) :=
  (fun w => Function.update s (eQ Mc0 tOut) (w.take n)) <$>
    ProbOracleComp.query ((0 : Fin 1), Qc n s)

/-- The clocks. -/
noncomputable def tP : ℕ := Prog.timeBoundT (prepP n (CTRR.Nc p n n)) (ℓg p n n)
noncomputable def tQP : ℕ := queryTime n n + Prog.timeBoundT (postP n) (ℓg p n n)
noncomputable def tR : ℕ := tP p n + (tQP p n + tN p n n + 1)

/-- The program of a round. -/
noncomputable def roundF (s : Fin (nT Mc0) → List Bool) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (nT Mc0) → List Bool) :=
  vF (prepP n (CTRR.Nc p n n)) s >>= fun s' =>
    if s' (eW Mc0 28) = [] then vF (Prog.nop (2 : Fin 42)) s' else qF n s' >>= vF (postP n)

theorem srP : SRuns (mP p n) (tP p n) (PR p n) (vF (prepP n (CTRR.Nc p n n))) :=
  ((srunsView Mc0 _ (wf_of_lf _ (lf_prepP n _)) (ℓg p n n)).lift).mono le_rfl
    fun s ⟨q, msg, rem, c, pad, hI, hs⟩ => by subst hs; rw [G_comp]; exact fits_VR p n hI

theorem srN : SRuns mN (tN p n n) (PR p n) (vF (Prog.nop (2 : Fin 42))) :=
  ((srunsView Mc0 _ (wf_of_lf _ (lf_nop' _)) (ℓg p n n)).lift).mono le_rfl
    fun s ⟨q, msg, rem, c, pad, hI, hs⟩ => by subst hs; rw [G_comp]; exact fits_VR p n hI

theorem srQ : SRuns CTRR.mQ (queryTime n n) (PQ p n) (qF n) :=
  (srunsQuery (0 : Fin 1) (eQ Mc0) n n (Qc n)).mono le_rfl
    fun s ⟨q, msg, rem, c, pad, hI, hrem, hs⟩ => by
      subst hs
      have h33 : Qc n (G Mc0 q (VP n msg rem c pad)) = qW n rem c := by
        simp [Qc, VP, VR_apply]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [eQ_in, G_eW, h33]; simp [VP]
      · rw [h33, length_qW]; omega
      · rw [eQ_out, G_eW]; simp [VP, VR_apply]
      · rw [eQ_2, G_eW]; simp [VP, VR_apply]

theorem srPo : SRuns (mPo n) (Prog.timeBoundT (postP n) (ℓg p n n)) (PPo p n) (vF (postP n)) :=
  ((srunsView Mc0 _ (wf_of_lf _ (lf_postP n)) (ℓg p n n)).lift).mono le_rfl
    fun s ⟨q, msg, rem, c, pad, a, hI, _, ha, hs⟩ => by
      subst hs; rw [G_comp]; exact fits_VQ p n hI ha

theorem tQ {s a : Fin (nT Mc0) → List Bool} (hs : PQ p n s) (ha : Supp (qF n s) a) :
    PPo p n a := by
  obtain ⟨q, msg, rem, c, pad, hI, hrem, rfl⟩ := hs
  obtain ⟨w, -, rfl⟩ := supp_map ha
  rw [eQ_out, update_G]
  exact ⟨q, msg, rem, c, pad, w.take n, hI, hrem, List.length_take_le _ _, rfl⟩

theorem tPo {s a : Fin (nT Mc0) → List Bool} (hs : PPo p n s) (ha : Supp (vF (postP n) s) a) :
    PR p n a := by
  obtain ⟨q, msg, rem, c, pad, w, hI, hrem, hw, rfl⟩ := hs
  rw [supp_view _ (cf_postP n) ha, run_postP]
  exact ⟨q, msg, rem.drop n, w, pad ++ w.take n, invR_post p n hI hrem hw, rfl⟩

theorem tNop {s a : Fin (nT Mc0) → List Bool} (hs : PR p n s)
    (ha : Supp (vF (Prog.nop (2 : Fin 42)) s) a) : PR p n a := by
  obtain ⟨q, msg, rem, c, pad, hI, rfl⟩ := hs
  rw [supp_view _ (cf_nop' _) ha, run_nop]
  exact ⟨q, msg, rem, c, pad, hI, rfl⟩

theorem tPrep {s a : Fin (nT Mc0) → List Bool} (hs : PR p n s)
    (ha : Supp (vF (prepP n (CTRR.Nc p n n)) s) a) :
    (a (eW Mc0 28) ≠ [] → PQ p n a) ∧ (a (eW Mc0 28) = [] → PR p n a) := by
  obtain ⟨q, msg, rem, c, pad, hI, rfl⟩ := hs
  rw [supp_view _ (cf_prepP n _) ha]
  have hc := CTRR.Nc_ge p n n
  by_cases hrem : rem = []
  · subst hrem
    rw [run_prepP_nil]
    exact ⟨fun h => absurd (by simp [VR_apply]) h, fun _ => ⟨q, msg, [], c, pad, hI, rfl⟩⟩
  · rw [run_prepP_cons n _ msg rem c pad hrem (by omega)]
    exact ⟨fun _ => ⟨q, msg, rem, c, pad, hI, hrem, rfl⟩, fun h => absurd h (by simp [VP])⟩

/-- **One round keeps the invariant.** -/
theorem srRound : SRuns (roundM p n) (tR p n) (PR p n) (roundF p n) := by
  have hQP := (srQ p n).seq (srPo p n) fun s hs a ha => tQ p n hs ha
  have hBr := SRuns.branch (eW Mc0 28) (hQP.mono (t' := tQP p n + tN p n n)
      (by unfold tQP; omega) fun s h => h)
    ((srN p n).mono (t' := tQP p n + tN p n n) (by omega) fun s h => h)
  exact (srP p n).seq hBr fun s hs a ha => tPrep p n hs ha

theorem supp_round {s a : Fin (nT Mc0) → List Bool} (hs : PR p n s)
    (ha : Supp (roundF p n s) a) : PR p n a := by
  obtain ⟨a', h1, h2⟩ := supp_bind ha
  have hp := tPrep p n hs h1
  by_cases h28 : a' (eW Mc0 28) = []
  · rw [if_pos h28] at h2
    exact tNop p n (hp.2 h28) h2
  · rw [if_neg h28] at h2
    obtain ⟨a'', h3, h4⟩ := supp_bind h2
    exact tPo p n (tQ p n (hp.1 h28) h3) h4

/-- **`k` rounds then nothing.** -/
theorem srRounds (k : ℕ) :
    SRuns (repM (roundM p n) mN k) (k * tR p n + tN p n n) (PR p n)
      (repF (roundF p n) (vF (Prog.nop (2 : Fin 42))) k) :=
  SRuns.rep (srRound p n) (srN p n) (fun s hs a ha => supp_round p n hs ha) k

end Round

/-! ### The specification of the handler routine -/

section Main

variable (p : Cipher.Params) (b : Bool) (n ℓ : ℕ)

/-- The clocks. -/
noncomputable def tB : ℕ := Prog.timeBoundT (stB b n (CTRR.Nc p n n)) (ℓg p n n)
noncomputable def tF : ℕ := Prog.timeBoundT finP (ℓg p n n)
noncomputable def tY : ℕ := tB p b n + (ℓ * tR p n + tN p n n) + tF p n + tN p n n

/-- **The clock of the handler routine.** -/
noncomputable def tMain : ℕ := takeTime (Lq p.msgLens) +
  Prog.timeBoundT (EtMR.stA (CTRR.Nc p n n) (Lq p.msgLens) 0 (EtMR.lsE p)) (ℓg p n n) + (tY p b n ℓ + 1)

/-- **The program of the handler routine.** -/
noncomputable def mainF (s : Fin (nT Mc0) → List Bool) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (nT Mc0) → List Bool) :=
  (pure (Function.update s (eT Mc0 tOut) ((s (eT Mc0 tIn)).take (Lq p.msgLens + 1))) >>=
    vF (EtMR.stA (CTRR.Nc p n n) (Lq p.msgLens) 0 (EtMR.lsE p))) >>= fun s' =>
  if s' (eW Mc0 29) = [] then vF (Prog.nop (2 : Fin 42)) s'
  else (vF (stB b n (CTRR.Nc p n n)) s' >>= repF (roundF p n) (vF (Prog.nop (2 : Fin 42))) ℓ) >>=
    vF finP

theorem srB : SRuns (mB p b n) (tB p b n) (PB p) (vF (stB b n (CTRR.Nc p n n))) :=
  ((srunsView Mc0 _ (wf_stB b n _) (ℓg p n n)).lift).mono le_rfl
    fun s ⟨q, _, hs⟩ => by subst hs; rw [G_comp]; exact fits_W2 p n n q

theorem srF : SRuns mF (tF p n) (PR p n) (vF finP) :=
  ((srunsView Mc0 _ (wf_of_lf _ lf_finP) (ℓg p n n)).lift).mono le_rfl
    fun s ⟨q, msg, rem, c, pad, hI, hs⟩ => by subst hs; rw [G_comp]; exact fits_VR p n hI

/-- The view after stage B. -/
theorem law_W2 (q : List Bool) (msg : List Bool) (h : CPACipher.lorPair p b q = some msg) :
    Prog.law (stB b n (CTRR.Nc p n n)) (CTRR.W2 p q) = (uniformWord n).map fun x => VR msg msg x x := by
  obtain ⟨m₀, m₁, hq, h0, h1, rfl⟩ := lorPair_some p h
  have hv : (CPACipher.lorPair p false q).isSome = true := by
    rw [← lorPair_isSome p b q, h]; rfl
  have hc := CTRR.Nc_ge p n n
  have hL := maxL_le_Lq p
  have hqL : q.length ≤ Lq p.msgLens := by
    rw [hq, len_pair]; have := le_maxL _ h0; have := le_maxL _ h1; unfold Lq; omega
  have htake : q.take (Lq p.msgLens + 1) = q := take_eq_of_valid p q hv
  have h0' := le_maxL _ h0
  have h1' := le_maxL _ h1
  refine law_stB n (CTRR.Nc p n n) b (CTRR.W2 p q) m₀ m₁ ?_ ?_ ?_ (by rw [← hq]; omega) (by omega)
    (by omega)
  · have hg := gA_W p q
    rw [hv, htake] at hg
    simp [CTRR.W2, vA, hg, htake, ← hq]
  · intro i a c d; simp [CTRR.W2, vA, a, c, d]
  · simp [CTRR.W2, vA]

theorem tB' (hmsg : ∀ msg, Cipher.IsMsg p msg → CTR.blocks n msg * n = msg.length)
    {s a : Fin (nT Mc0) → List Bool} (hs : PB p s)
    (ha : Supp (vF (stB b n (CTRR.Nc p n n)) s) a) : PR p n a := by
  obtain ⟨q, hv, rfl⟩ := hs
  have hS := supp_sample ha
  rw [eval_view] at hS
  rcases hl : CPACipher.lorPair p b q with _ | msg
  · rw [← lorPair_isSome p b q, hl] at hv; cases hv
  rw [law_W2 p b n q msg hl, PMF.map_comp, PMF.mem_support_map_iff] at hS
  obtain ⟨x, hx, rfl⟩ := hS
  obtain ⟨m₀, m₁, -, h0, h1, hmb⟩ := lorPair_some p hl
  have hmM : Cipher.IsMsg p msg := by rw [hmb]; cases b <;> assumption
  have hxl := BitString.length_of_mem_support_uniformList hx
  refine ⟨q, msg, msg, x, x, ⟨le_maxL _ hmM, hxl.le,
    ⟨CTR.blocks n msg, (hmsg msg hmM).symm⟩, by omega⟩, rfl⟩

theorem supp_rounds : ∀ (k : ℕ) (s : Fin (nT Mc0) → List Bool), PR p n s → ∀ a,
    Supp (repF (roundF p n) (vF (Prog.nop (2 : Fin 42))) k s) a → PR p n a
  | 0, s, hs, a, ha => tNop p n hs ha
  | k + 1, s, hs, a, ha => by
    obtain ⟨a', h1, h2⟩ := supp_bind ha
    exact supp_rounds k a' (supp_round p n hs h1) a h2

/-- **The specification of the handler routine.** -/
theorem sruns_main (hmsg : ∀ msg, Cipher.IsMsg p msg → CTR.blocks n msg * n = msg.length) :
    SRuns (mainM p b n ℓ) (tMain p b n ℓ) CTRR.P0 (mainF p b n ℓ) := by
  have hBR := (srB p b n).seq (srRounds p n ℓ) fun s hs a ha => tB' p b n hmsg hs ha
  have hY := hBR.seq (srF p n) fun s hs a ha => by
    obtain ⟨a', h1, h2⟩ := supp_bind ha
    exact supp_rounds p n ℓ a' (tB' p b n hmsg hs h1) a h2
  have hBr := SRuns.branch (eW Mc0 29) (hY.mono (t' := tY p b n ℓ) (by unfold tY; omega)
      fun s h => h)
    ((CTRR.srZ p n n).mono (t' := tY p b n ℓ) (by unfold tY; omega) fun s h => h)
  have hTA := (CTRR.srT p).seq (CTRR.srA p n n) fun s hs a ha => CTRR.tT p hs ha
  exact hTA.seq hBr fun s hs a ha => by
    obtain ⟨a', h1, h2⟩ := supp_bind ha
    exact CTRR.tA p n n (CTRR.tT p hs h1) h2

end Main

end Foundations.CBCR
