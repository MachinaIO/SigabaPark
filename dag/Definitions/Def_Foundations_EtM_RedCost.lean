import Definitions.Def_Foundations_EtM_CIFinal

/-!
# The costs of the EtM reductions

Polynomial cost bounds for `B_cpa = machCPA` and `B_mac = machCI`
(`Def_Foundations_EtM_CPAFinal`, `Def_Foundations_EtM_CIFinal`):
`cost B ≤ K · (Cipher.cost e + MAC.cost mac)^6 · cost A`, with `K` depending only on
`λ, pE, pM` (`cost_machCPA_le`, `cost_machCI_le`).

The factor comes from the forwarding inliner (`InlineFwd.cost_fwdMachine_le`): it multiplies
`3^m` (`m = 45 + 2 · tapes` scratch tapes, so `≤ 3^51 · X^2`), the numbers of states of the
routines (`≤ c · X^2`, the machine phase having `(states + 1)(time + 1) + …` states) and their
logarithm (`≤ c · X^2`), plus the clocks (`≤ c · X^2`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.EtMR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.TidyRun

/-! ### Generic bounds -/

theorem size_le_pcount : ∀ (p : Prog 42), p.LoopFree → p.size ≤ 60 * pcount p
  | .prim a, _ => by cases a <;> simp [Prog.size, pcount, Prim.pad]
  | .coin _, _ => by simp [Prog.size, pcount]
  | .seq p q, h => by
    have := size_le_pcount p h.1; have := size_le_pcount q h.2
    simp only [Prog.size, pcount]; omega
  | .ifBlank _ p q, h => by
    have := size_le_pcount p h.1; have := size_le_pcount q h.2
    simp only [Prog.size, pcount]; omega
  | .ifBit _ p q, h => by
    have := size_le_pcount p h.1; have := size_le_pcount q h.2
    simp only [Prog.size, pcount]; omega
  | .loop _ _, h => h.elim

theorem natCard_prog (p : Prog 42) : Nat.card p.State = p.size := by
  rw [Nat.card_eq_fintype_card, Prog.card_state]

theorem pow_tapes_le (M : Machine) : 3 ^ M.tapes ≤ M.cost := by
  have hs : 1 ≤ M.states := Fin.pos M.machine.initial
  have : 3 ^ M.tapes ≤ M.descLen := by
    unfold Machine.descLen Machine.entryBits
    have h1 : 1 ≤ 6 * M.states * 3 ^ (0 : ℕ) * (4 + 4 * M.tapes + 4 * 0 + Nat.size 0 + M.states.size) := by
      have : 0 < 4 + 4 * M.tapes + 4 * 0 + Nat.size 0 + M.states.size := by omega
      apply Nat.succ_le_of_lt
      positivity
    calc 3 ^ M.tapes = 3 ^ M.tapes * 1 := by ring
      _ ≤ 3 ^ M.tapes * (6 * M.states * 3 ^ (0 : ℕ) *
          (4 + 4 * M.tapes + 4 * 0 + Nat.size 0 + M.states.size)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  unfold Machine.cost; omega

theorem tapes_le (M : Machine) : M.tapes ≤ M.cost :=
  (Nat.lt_pow_self (by norm_num)).le.trans (pow_tapes_le M)

theorem time_le_cost (M : Machine) : M.time ≤ M.cost := by unfold Machine.cost; omega

theorem machTime_le (M : Machine) : machTime M ≤ 30 * M.cost ^ 2 := by
  have h1 := M.one_le_cost
  have h2 := tapes_le M
  have h3 := time_le_cost M
  unfold machTime tidyTime cleanTime
  have : M.tapes * (5 * M.time + 5) ≤ M.cost * (5 * M.cost + 5) := Nat.mul_le_mul h2 (by omega)
  have h4 : M.cost ≤ M.cost ^ 2 := by nlinarith
  nlinarith

theorem sign_cost_le (mac : Impl MAC.sig) : (Sm mac).cost ≤ MAC.cost mac := by
  show (mac.machine MAC.Alg.sign).cost ≤ _
  unfold Machine.cost MAC.cost; omega

theorem enc_cost_le (e : Impl Cipher.sig) : (Em e).cost ≤ Cipher.cost e := by
  show (e.machine Cipher.Alg.enc).cost ≤ _
  unfold Machine.cost Cipher.cost; omega

/-! ### Numbers of primitives of the stage programs -/

theorem pcount_clrs : ∀ is : List (Fin 42), pcount (clrs is) = is.length + 1
  | [] => by simp [clrs, Prog.nop, pcount]
  | _ :: is => by simp [clrs, pcount, pcount_clrs is]; omega

theorem pcount_keepP (ks : List (Fin 42)) : pcount (keepP ks) ≤ 43 := by
  rw [keepP, pcount_clrs]
  have := List.length_filter_le (fun i => decide (i ∉ ks)) (List.finRange 42)
  simp at this ⊢; omega

theorem pcount_nop42 (j : Fin 42) : pcount (Prog.nop j) = 1 := by simp [Prog.nop, pcount]

theorem pcount_parseP (N T0 : ℕ) (L : List ℕ) :
    pcount (parseP N T0 L) ≤ 34 * N + T0 + (L.map (· + 11)).sum + 60 := by
  simp only [parseP, pcount, pcount_rdN, pcount_pairP, pcount_dropN', pcount_msgChk, flagP, cleanP,
    pcount_nop42]
  omega

theorem pcount_stA (N T0 lim : ℕ) (Ls : List ℕ) :
    pcount (stA N T0 lim Ls) ≤ 44 * N + T0 + lim + (Ls.map (· + 11)).sum + 140 := by
  have := pcount_keepP [1, 2, 29, 36]
  have := pcount_parseP N T0 Ls
  simp only [stA, pcount, pcount_frmN, DHM.pcount_emitW, List.length_replicate,
    pcount_nop42]
  omega

theorem pcount_stB (pw : List Bool) (N : ℕ) :
    pcount (stB pw N) ≤ 10 * N + 2 * pw.length + 20 := by
  simp only [stB, pcount, pcount_frmN, DHM.pcount_emitW, Prog.length_frame]
  omega

theorem pcount_stC (N : ℕ) : pcount (stC N) ≤ 30 * N + 100 := by
  have := pcount_keepP [1, 2]
  simp only [stC, pcount, pcount_frmN, pcount_dec1P]
  omega

theorem pcount_ciA (N : ℕ) (pw : List Bool) (Ls : List ℕ) :
    pcount (ciA N pw Ls) ≤ 10 * N + 2 * pw.length + (Ls.map (· + 11)).sum + 70 := by
  have := pcount_keepP [1, 2, 29, 40]
  simp only [ciA, pcount, pcount_frmN, pcount_msgChk, DHM.pcount_emitW, Prog.length_frame,
    pcount_nop42]
  omega

theorem pcount_ciB (N lim : ℕ) : pcount (ciB N lim) ≤ 30 * N + lim + 100 := by
  have := pcount_keepP [1, 2, 8, 29, 36]
  simp only [ciB, pcount, pcount_frmN, pcount_dec1P, DHM.pcount_emitW, List.length_replicate]
  omega

theorem pcount_ciC (N : ℕ) : pcount (ciC N) ≤ 10 * N + 50 := by
  have := pcount_keepP [1, 2]
  simp only [ciC, pcount, pcount_frmN]
  omega

theorem size_le_self' (n : ℕ) : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

/-! ### The cost of `B_cpa` -/

section CostCPA

variable (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig)
  (mac : Impl MAC.sig)

/-- The size of the parameters. -/
def PnC : ℕ := Lq pE.msgLens + pM.keyLen + (MAC.paramsWord pM).length + 5

/-- The sum of the message-length tests. -/
noncomputable def SL : ℕ := ((lsE pE).map (· + 11)).sum

theorem X_ge (e : Impl Cipher.sig) (mac : Impl MAC.sig) : 1 ≤ Cipher.cost e + MAC.cost mac := by
  have := (Sm mac).one_le_cost; have := sign_cost_le mac; omega

theorem limE_le : limE e ≤ Cipher.cost e + MAC.cost mac := by
  have := time_le_cost (Em e); have := enc_cost_le e; unfold limE; simp only [Em] at *; omega

theorem Smtime_le : (Sm mac).time ≤ Cipher.cost e + MAC.cost mac := by
  have := time_le_cost (Sm mac); have := sign_cost_le mac; omega

theorem Nc_le : Nc pE pM e mac ≤ PnC pE pM * (Cipher.cost e + MAC.cost mac) := by
  have h1 := limE_le e mac; have h2 := Smtime_le e mac; have hX := X_ge e mac
  unfold Nc PnC
  nlinarith

/-- **The cost factor of `B_cpa`.** -/
noncomputable def KC : ℕ := 0

end CostCPA

section CostCPA2

variable (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig)
  (mac : Impl MAC.sig)

theorem natCard_option' {α : Type} [Finite α] : Nat.card (Option α) = Nat.card α + 1 := by
  rw [Nat.card_congr (Equiv.optionEquivSumPUnit.{0, 0} α), Nat.card_sum]
  simp

theorem natCard_QTS : Nat.card MultiTapePTM.QueryTakeState = 4 := by
  have := Nat.card_eq_of_bijective (fun i : Fin 4 => ([.marker, .bit, .submit, .copyReply] :
    List MultiTapePTM.QueryTakeState)[i]) ⟨?_, ?_⟩
  · rw [← this]; simp
  · intro a b h; fin_cases a <;> fin_cases b <;> simp_all
  · intro q; cases q
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

theorem card_HfC0 : Fintype.card (HfC secBits pE pM e mac 0).State ≤
    2 * Lq pE.msgLens + 40 + (stA (Nc pE pM e mac) (Lq pE.msgLens) (limE e) (lsE pE)).size +
      (stB (MAC.paramsWord pM) (Nc pE pM e mac)).size + machStates (Sm mac) +
        (stC (Nc pE pM e mac)).size + (Prog.nop (2 : Fin 42)).size := by
  simp only [HfC, if_true]
  rw [states_fwdF]
  simp only [Nat.card_sum, natCard_option', natCard_prog, natCard_QTS, natCard_clearListState,
    List.length_finRange]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_prod, Fintype.card_option]
  unfold machStates
  have : Fintype.card MultiTapeTM.MarkWorkState = 2 := rfl
  have : Fintype.card MultiTapeTM.RewindWorkState = 2 := rfl
  have : Fintype.card MultiTapeTM.RewindState = 2 := rfl
  omega

theorem card_HfC1 : Fintype.card (HfC secBits pE pM e mac 1).State =
    (fetchP pM.keyLen (w0 secBits pE pM)).size := by
  simp only [HfC, show (1 : Fin 2) ≠ 0 by decide, if_false]
  rw [states_fwdF]
  exact natCard_prog _

end CostCPA2

/-! ### The factor of the forwarding inliner -/

section Factor

open Foundations.InlineFwd

/-- **The factor of the forwarding inliner** with two channels, one host channel and
`m = 45 + 2k` scratch tapes, from bounds `3^k ≤ X`, `k ≤ X`, the states `≤ PZ · X²` and the clocks
and answers `≤ PQ · X²`. -/
theorem factor_le {m : ℕ} (Hf : Fin 2 → Relay.FwdRoutine (m + 3) 1) (Q L k X PZ PQ : ℕ)
    (hm : m = 45 + 2 * k) (hX : 1 ≤ X) (h3k : 3 ^ k ≤ X) (hk : k ≤ X)
    (hZ : 1 + ∑ o, (9 + (Fintype.card (Hf o).State + 1)) ≤ PZ * X ^ 2)
    (hQ : Q + 2 * L + 30 ≤ PQ * X ^ 2) :
    fwdFactor0 Hf Q L 0 * wsFactor 0 ≤
      (18 * (360 * 3 ^ 51 * (PZ + 4) * (PZ + 226) + PQ) + 1) * 6 * X ^ 6 := by
  set Z := 1 + ∑ o, (9 + (Fintype.card (Hf o).State + 1)) with hZdef
  have hst : ∀ o, (H₀ Hf o).states = Fintype.card (Hf o).State + 1 := fun o => by
    show Fintype.card (Option (Hf o).State) = _
    exact Fintype.card_option
  have hZ' : (1 + ∑ o, (9 + (H₀ Hf o).states)) = Z := by simp only [hst, hZdef]
  have hX2 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have hX6 : X ^ 2 ≤ X ^ 6 := Nat.pow_le_pow_right hX (by norm_num)
  have h1 : 3 ^ (2 * 2 + 2 + m) ≤ 3 ^ 51 * X ^ 2 := by
    rw [hm, show 2 * 2 + 2 + (45 + 2 * k) = 51 + 2 * k by ring, pow_add, pow_mul']
    refine Nat.mul_le_mul_left _ ?_
    have := Nat.mul_le_mul h3k h3k
    calc (3 ^ k) ^ 2 = 3 ^ k * 3 ^ k := sq _
      _ ≤ X * X := this
      _ = X ^ 2 := (sq X).symm
  have h2 : Z + 4 ≤ (PZ + 4) * X ^ 2 := by nlinarith
  have hsz := size_le_self' Z
  have h3 : 4 * (2 * 2 + 2 + m) + 14 + Nat.size Z ≤ (PZ + 226) * X ^ 2 := by
    have hkX : k ≤ X ^ 2 := hk.trans (by nlinarith)
    rw [hm]; nlinarith
  have hD : linDescFactor (H₀ Hf) ≤ 360 * 3 ^ 51 * (PZ + 4) * (PZ + 226) * X ^ 6 := by
    unfold linDescFactor
    simp only [hZ']
    calc 360 * 3 ^ (2 * 2 + 2 + m) * (Z + 4) * (4 * (2 * 2 + 2 + m) + 14 + Nat.size Z)
        ≤ 360 * (3 ^ 51 * X ^ 2) * ((PZ + 4) * X ^ 2) * ((PZ + 226) * X ^ 2) := by gcongr
      _ = 360 * 3 ^ 51 * (PZ + 4) * (PZ + 226) * X ^ 6 := by ring
  have hc : chanFactor 1 = 18 := by simp [chanFactor]
  have hw : wsFactor 0 = 6 := by simp [wsFactor]
  unfold fwdFactor0 linFactor
  rw [hc, hw]
  have hQ6 : Q + 2 * L + 4 * 2 + 22 ≤ PQ * X ^ 6 := by
    have := Nat.mul_le_mul_left PQ hX6; omega
  have h16 : 1 ≤ X ^ 6 := Nat.one_le_pow _ _ hX
  calc (18 * (linDescFactor (H₀ Hf) + (Q + 2 * L + 4 * 2 + 22)) + (2 * 0 + 1)) * 6
      ≤ (18 * (360 * 3 ^ 51 * (PZ + 4) * (PZ + 226) * X ^ 6 + PQ * X ^ 6) + X ^ 6) * 6 := by
        gcongr
    _ = (18 * (360 * 3 ^ 51 * (PZ + 4) * (PZ + 226) + PQ) + 1) * 6 * X ^ 6 := by ring

end Factor

/-! ### Clocks of loop-free programs -/

theorem tb_gen {T pc M c f X : ℕ} (hX : 1 ≤ X) (hT : T ≤ pc * (2 * (M + pc) + 5))
    (h1 : pc ≤ c * X) (h2 : M ≤ f * X) : T ≤ c * (2 * f + 2 * c + 5) * X ^ 2 := by
  calc T ≤ pc * (2 * (M + pc) + 5) := hT
    _ ≤ (c * X) * (2 * (f * X + c * X) + 5 * X) := by gcongr; omega
    _ = c * (2 * f + 2 * c + 5) * X ^ 2 := by ring

theorem tbP {p : Prog 42} (hp : p.LoopFree) {B c f X : ℕ} (hX : 1 ≤ X) (h1 : pcount p ≤ c * X)
    (h2 : B ≤ f * X) : Prog.timeBoundT p (fun _ => B) ≤ c * (2 * f + 2 * c + 5) * X ^ 2 :=
  tb_gen hX (Prog.timeBoundT_le_pcount p hp _ (fun _ => le_rfl)) h1 h2

theorem sizeP {p : Prog 42} (hp : p.LoopFree) {c X : ℕ} (h1 : pcount p ≤ c * X) :
    p.size ≤ 60 * c * X := by
  have := size_le_pcount p hp; nlinarith

theorem lin_le {a c X : ℕ} (hX : 1 ≤ X) (h : a ≤ c) : a ≤ c * X := by nlinarith

/-! ### The cost of `B_cpa` -/

section CostCPA3

variable (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params)

/-- Coefficients. -/
noncomputable def kA : ℕ := 44 * PnC pE pM + Lq pE.msgLens + 1 + SL pE + 140
noncomputable def kB : ℕ := 10 * PnC pE pM + 2 * (MAC.paramsWord pM).length + 20
noncomputable def kC : ℕ := 30 * PnC pE pM + 100
noncomputable def kf : ℕ := 4 * PnC pE pM + 8

/-- The state coefficient. -/
noncomputable def PZC : ℕ := 21 + (fetchP pM.keyLen (w0 secBits pE pM)).size + 2 * Lq pE.msgLens + 40 +
  60 * (kA pE pM + kB pE pM + kC pE pM) + 20 + (Prog.nop (2 : Fin 42)).size

/-- The clock coefficient. -/
noncomputable def PQC : ℕ := (3 * Lq pE.msgLens + 11) + kA pE pM * (2 * kf pE pM + 2 * kA pE pM + 5) +
  1 + (4 * Lq pE.msgLens + 19) + 3 + kB pE pM * (2 * kf pE pM + 2 * kB pE pM + 5) + 30 +
  kC pE pM * (2 * kf pE pM + 2 * kC pE pM + 5) + (2 * kf pE pM + 7) +
  tF pM.keyLen (w0 secBits pE pM) + 2 * ((w0 secBits pE pM).length + 6) + 2 + 62

/-- **The cost factor of `B_cpa`.** -/
noncomputable def KCPA : ℕ :=
  111 * ((18 * (360 * 3 ^ 51 * (PZC secBits pE pM + 4) * (PZC secBits pE pM + 226) +
    PQC secBits pE pM) + 1) * 6)

variable (e : Impl Cipher.sig) (mac : Impl MAC.sig)

/-- **The cost of `B_cpa`**: `≤ KCPA · (Cipher.cost e + MAC.cost mac)^6 · cost A`. -/
theorem cost_machCPA_le (A : Machine 1) :
    (machCPA secBits pE pM e mac A).cost ≤
      KCPA secBits pE pM * (Cipher.cost e + MAC.cost mac) ^ 6 * A.cost := by
  set X := Cipher.cost e + MAC.cost mac with hXdef
  have hX : 1 ≤ X := X_ge e mac
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX2' : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have hlim : limE e ≤ X := limE_le e mac
  have hSt : (Sm mac).time ≤ X := Smtime_le e mac
  have hNc : Nc pE pM e mac ≤ PnC pE pM * X := Nc_le pE pM e mac
  have hNf : Nf pE pM e mac ≤ kf pE pM * X := by
    show 4 * Nc pE pM e mac + 8 ≤ _
    have h1 := lin_le hX (le_refl 8)
    calc _ ≤ 4 * (PnC pE pM * X) + 8 * X := by omega
      _ = kf pE pM * X := by unfold kf; ring
  have hpA : pcount (stA (Nc pE pM e mac) (Lq pE.msgLens) (limE e) (lsE pE)) ≤ kA pE pM * X := by
    have h := pcount_stA (Nc pE pM e mac) (Lq pE.msgLens) (limE e) (lsE pE)
    have h1 := lin_le hX (le_refl (Lq pE.msgLens))
    have h2 := lin_le hX (le_refl (SL pE))
    have h3 := lin_le hX (le_refl 140)
    simp only [SL] at h2 ⊢
    calc _ ≤ 44 * (PnC pE pM * X) + Lq pE.msgLens * X + X +
          ((lsE pE).map (· + 11)).sum * X + 140 * X := by omega
      _ = kA pE pM * X := by unfold kA SL; ring
  have hpB : pcount (stB (MAC.paramsWord pM) (Nc pE pM e mac)) ≤ kB pE pM * X := by
    have h := pcount_stB (MAC.paramsWord pM) (Nc pE pM e mac)
    have h1 := lin_le hX (le_refl (2 * (MAC.paramsWord pM).length + 20))
    calc _ ≤ 10 * (PnC pE pM * X) + (2 * (MAC.paramsWord pM).length + 20) * X := by omega
      _ = kB pE pM * X := by unfold kB; ring
  have hpC : pcount (stC (Nc pE pM e mac)) ≤ kC pE pM * X := by
    have h := pcount_stC (Nc pE pM e mac)
    have h1 := lin_le hX (le_refl 100)
    calc _ ≤ 30 * (PnC pE pM * X) + 100 * X := by omega
      _ = kC pE pM * X := by unfold kC; ring
  have hcost := (Sm mac).one_le_cost
  have hSc : (Sm mac).cost ≤ X := (sign_cost_le mac).trans (by omega)
  have hmS : machStates (Sm mac) ≤ 20 * X ^ 2 :=
    (machStates_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSc 2))
  have hmT : machTime (Sm mac) ≤ 30 * X ^ 2 :=
    (machTime_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSc 2))
  -- states
  have hc0 := card_HfC0 secBits pE pM e mac
  have hc1 := card_HfC1 secBits pE pM e mac
  have hsA := sizeP (lf_stA _ _ _ _) hpA
  have hsB := sizeP (lf_stB _ _) hpB
  have hsC := sizeP (lf_stC _) hpC
  have hZ : 1 + ∑ o, (9 + (Fintype.card (HfC secBits pE pM e mac o).State + 1)) ≤
      PZC secBits pE pM * X ^ 2 := by
    rw [Fin.sum_univ_two, hc1]
    have e1 := lin_le hX2' (le_refl (21 + (fetchP pM.keyLen (w0 secBits pE pM)).size +
      2 * Lq pE.msgLens + 40 + (Prog.nop (2 : Fin 42)).size))
    have e2 : 60 * kA pE pM * X ≤ 60 * kA pE pM * X ^ 2 := Nat.mul_le_mul_left _ hX2
    have e3 : 60 * kB pE pM * X ≤ 60 * kB pE pM * X ^ 2 := Nat.mul_le_mul_left _ hX2
    have e4 : 60 * kC pE pM * X ≤ 60 * kC pE pM * X ^ 2 := Nat.mul_le_mul_left _ hX2
    calc _ ≤ (21 + (fetchP pM.keyLen (w0 secBits pE pM)).size + 2 * Lq pE.msgLens + 40 +
          (Prog.nop (2 : Fin 42)).size) * X ^ 2 + 60 * kA pE pM * X ^ 2 +
          60 * kB pE pM * X ^ 2 + 60 * kC pE pM * X ^ 2 + 20 * X ^ 2 := by omega
      _ = PZC secBits pE pM * X ^ 2 := by unfold PZC; ring
  -- clocks
  have htA := tbP (lf_stA (Nc pE pM e mac) (Lq pE.msgLens) (limE e) (lsE pE)) hX hpA hNf
  have htB := tbP (lf_stB (MAC.paramsWord pM) (Nc pE pM e mac)) hX hpB hNf
  have htC := tbP (lf_stC (Nc pE pM e mac)) hX hpC hNf
  have htZ := tbP lf_nop2 hX (c := 1) (by simp [pcount_nop42]; omega) hNf
  have hQ : QC secBits pE pM e mac + 2 * LC secBits pE pM e mac + 30 ≤ PQC secBits pE pM * X ^ 2 := by
    have c1 := lin_le hX2' (le_refl (3 * Lq pE.msgLens + 11))
    have c2 := lin_le hX2' (le_refl (4 * Lq pE.msgLens + 19))
    have c3 := lin_le hX2' (le_refl (tF pM.keyLen (w0 secBits pE pM)))
    have c4 := lin_le hX2' (le_refl (2 * ((w0 secBits pE pM).length + 6)))
    have c5 := lin_le hX2' (le_refl 62)
    have hlim2 : 3 * limE e ≤ 3 * X ^ 2 := by omega
    have hSt2 : 2 * (Sm mac).time ≤ 2 * X ^ 2 := by omega
    have hZ7 : 1 * (2 * kf pE pM + 2 * 1 + 5) * X ^ 2 = (2 * kf pE pM + 7) * X ^ 2 := by ring
    rw [hZ7] at htZ
    calc _ ≤ (3 * Lq pE.msgLens + 11) * X ^ 2 +
          kA pE pM * (2 * kf pE pM + 2 * kA pE pM + 5) * X ^ 2 + 1 * X ^ 2 +
          (4 * Lq pE.msgLens + 19) * X ^ 2 + 3 * X ^ 2 +
          kB pE pM * (2 * kf pE pM + 2 * kB pE pM + 5) * X ^ 2 + 30 * X ^ 2 +
          kC pE pM * (2 * kf pE pM + 2 * kC pE pM + 5) * X ^ 2 + (2 * kf pE pM + 7) * X ^ 2 +
          tF pM.keyLen (w0 secBits pE pM) * X ^ 2 + 2 * ((w0 secBits pE pM).length + 6) * X ^ 2 +
          2 * X ^ 2 + 62 * X ^ 2 := by
          unfold QC LC tMain tY takeTime queryTime ℓf
          omega
      _ = PQC secBits pE pM * X ^ 2 := by unfold PQC; ring
  have hk3 : 3 ^ (Sm mac).tapes ≤ X := (pow_tapes_le _).trans hSc
  have hk : (Sm mac).tapes ≤ X := (tapes_le _).trans hSc
  have hF := factor_le (HfC secBits pE pM e mac) (QC secBits pE pM e mac) (LC secBits pE pM e mac)
    (Sm mac).tapes X (PZC secBits pE pM) (PQC secBits pE pM) (by simp [mTapes]; ring) hX hk3 hk hZ hQ
  have h1 := InlineFwd.cost_fwdMachine_le (HfC secBits pE pM e mac) (Fetch.fetch A) []
    (QC secBits pE pM e mac) (LC secBits pE pM e mac)
  have h2 := Fetch.cost_fetch_le A
  unfold machCPA
  calc _ ≤ (InlineFwd.fwdFactor0 (HfC secBits pE pM e mac) (QC secBits pE pM e mac)
        (LC secBits pE pM e mac) [].length * InlineFwd.wsFactor [].length) * (Fetch.fetch A).cost := h1
    _ ≤ ((18 * (360 * 3 ^ 51 * (PZC secBits pE pM + 4) * (PZC secBits pE pM + 226) +
          PQC secBits pE pM) + 1) * 6 * X ^ 6) * (111 * A.cost) := Nat.mul_le_mul hF h2
    _ = _ := by unfold KCPA; ring

end CostCPA3

/-! ### The cost of `B_mac` -/

section CostCI

variable (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig)
  (mac : Impl MAC.sig)

theorem card_HfI0 : Fintype.card (HfI secBits pE pM e mac 0).State ≤
    2 * LcE pE + 40 + (ciA (Ni pE e mac) (Cipher.paramsWord pE) (lsE pE)).size +
      (ciB (Ni pE e mac) (limS mac)).size + machStates (Em e) +
        (ciC (Ni pE e mac)).size + (Prog.nop (2 : Fin 42)).size := by
  simp only [HfI, if_true]
  rw [states_fwdF]
  simp only [Nat.card_sum, natCard_option', natCard_prog, natCard_QTS, natCard_clearListState,
    List.length_finRange]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_prod, Fintype.card_option]
  unfold machStates
  have : Fintype.card MultiTapeTM.MarkWorkState = 2 := rfl
  have : Fintype.card MultiTapeTM.RewindWorkState = 2 := rfl
  have : Fintype.card MultiTapeTM.RewindState = 2 := rfl
  omega

theorem card_HfI1 : Fintype.card (HfI secBits pE pM e mac 1).State =
    (fetchP pE.keyLen (w0 secBits pE pM)).size := by
  simp only [HfI, show (1 : Fin 2) ≠ 0 by decide, if_false]
  rw [states_fwdF]
  exact natCard_prog _

def PnI : ℕ := LcE pE + pE.keyLen + (Cipher.paramsWord pE).length + 5

theorem Emtime_le : (Em e).time ≤ Cipher.cost e + MAC.cost mac := by
  have := time_le_cost (Em e); have := enc_cost_le e; omega

theorem Ni_le : Ni pE e mac ≤ PnI pE * (Cipher.cost e + MAC.cost mac) := by
  have h1 := Emtime_le e mac; have h2 := Smtime_le e mac; have hX := X_ge e mac
  unfold Ni PnI limS
  nlinarith

end CostCI

section CostCI2

variable (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params)

noncomputable def jA : ℕ := 10 * PnI pE + 2 * (Cipher.paramsWord pE).length + SL pE + 70
noncomputable def jB : ℕ := 30 * PnI pE + 101
noncomputable def jC : ℕ := 10 * PnI pE + 50
noncomputable def jf : ℕ := 4 * PnI pE + 8

noncomputable def PZI : ℕ := 21 + (fetchP pE.keyLen (w0 secBits pE pM)).size + 2 * LcE pE + 40 +
  60 * (jA pE + jB pE + jC pE) + 20 + (Prog.nop (2 : Fin 42)).size

noncomputable def PQI : ℕ := (3 * LcE pE + 11) + jA pE * (2 * jf pE + 2 * jA pE + 5) + 1 + 30 +
  jB pE * (2 * jf pE + 2 * jB pE + 5) + 19 + jC pE * (2 * jf pE + 2 * jC pE + 5) +
  (2 * jf pE + 7) + tF pE.keyLen (w0 secBits pE pM) + 2 * ((w0 secBits pE pM).length + 6) + 4 + 62

/-- **The cost factor of `B_mac`.** -/
noncomputable def KCI : ℕ :=
  111 * ((18 * (360 * 3 ^ 51 * (PZI secBits pE pM + 4) * (PZI secBits pE pM + 226) +
    PQI secBits pE pM) + 1) * 6)

variable (e : Impl Cipher.sig) (mac : Impl MAC.sig)

/-- **The cost of `B_mac`**: `≤ KCI · (Cipher.cost e + MAC.cost mac)^6 · cost A`. -/
theorem cost_machCI_le (A : Machine 1) :
    (machCI secBits pE pM e mac A).cost ≤
      KCI secBits pE pM * (Cipher.cost e + MAC.cost mac) ^ 6 * A.cost := by
  set X := Cipher.cost e + MAC.cost mac with hXdef
  have hX : 1 ≤ X := X_ge e mac
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX2' : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have hET : (Em e).time ≤ X := Emtime_le e mac
  have hSt : limS mac ≤ X := Smtime_le e mac
  have hNc : Ni pE e mac ≤ PnI pE * X := Ni_le pE e mac
  have hNf : 4 * Ni pE e mac + 8 ≤ jf pE * X := by
    have h1 := lin_le hX (le_refl 8)
    calc _ ≤ 4 * (PnI pE * X) + 8 * X := by omega
      _ = jf pE * X := by unfold jf; ring
  have hpA : pcount (ciA (Ni pE e mac) (Cipher.paramsWord pE) (lsE pE)) ≤ jA pE * X := by
    have h := pcount_ciA (Ni pE e mac) (Cipher.paramsWord pE) (lsE pE)
    have h1 := lin_le hX (le_refl (2 * (Cipher.paramsWord pE).length + 70))
    have h2 := lin_le hX (le_refl (SL pE))
    simp only [SL] at h2 ⊢
    calc _ ≤ 10 * (PnI pE * X) + ((lsE pE).map (· + 11)).sum * X +
          (2 * (Cipher.paramsWord pE).length + 70) * X := by omega
      _ = jA pE * X := by unfold jA SL; ring
  have hpB : pcount (ciB (Ni pE e mac) (limS mac)) ≤ jB pE * X := by
    have h := pcount_ciB (Ni pE e mac) (limS mac)
    have h1 := lin_le hX (le_refl 100)
    calc _ ≤ 30 * (PnI pE * X) + X + 100 * X := by omega
      _ = jB pE * X := by unfold jB; ring
  have hpC : pcount (ciC (Ni pE e mac)) ≤ jC pE * X := by
    have h := pcount_ciC (Ni pE e mac)
    have h1 := lin_le hX (le_refl 50)
    calc _ ≤ 10 * (PnI pE * X) + 50 * X := by omega
      _ = jC pE * X := by unfold jC; ring
  have hcost := (Em e).one_le_cost
  have hSc : (Em e).cost ≤ X := (enc_cost_le e).trans (by omega)
  have hmS : machStates (Em e) ≤ 20 * X ^ 2 :=
    (machStates_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSc 2))
  have hmT : machTime (Em e) ≤ 30 * X ^ 2 :=
    (machTime_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSc 2))
  have hc0 := card_HfI0 secBits pE pM e mac
  have hc1 := card_HfI1 secBits pE pM e mac
  have hsA := sizeP (lf_ciA _ _ _) hpA
  have hsB := sizeP (lf_ciB _ _) hpB
  have hsC := sizeP (lf_ciC _) hpC
  have hZ : 1 + ∑ o, (9 + (Fintype.card (HfI secBits pE pM e mac o).State + 1)) ≤
      PZI secBits pE pM * X ^ 2 := by
    rw [Fin.sum_univ_two, hc1]
    have e1 := lin_le hX2' (le_refl (21 + (fetchP pE.keyLen (w0 secBits pE pM)).size +
      2 * LcE pE + 40 + (Prog.nop (2 : Fin 42)).size))
    have e2 : 60 * jA pE * X ≤ 60 * jA pE * X ^ 2 := Nat.mul_le_mul_left _ hX2
    have e3 : 60 * jB pE * X ≤ 60 * jB pE * X ^ 2 := Nat.mul_le_mul_left _ hX2
    have e4 : 60 * jC pE * X ≤ 60 * jC pE * X ^ 2 := Nat.mul_le_mul_left _ hX2
    calc _ ≤ (21 + (fetchP pE.keyLen (w0 secBits pE pM)).size + 2 * LcE pE + 40 +
          (Prog.nop (2 : Fin 42)).size) * X ^ 2 + 60 * jA pE * X ^ 2 +
          60 * jB pE * X ^ 2 + 60 * jC pE * X ^ 2 + 20 * X ^ 2 := by omega
      _ = PZI secBits pE pM * X ^ 2 := by unfold PZI; ring
  have htA := tbP (lf_ciA (Ni pE e mac) (Cipher.paramsWord pE) (lsE pE)) hX hpA hNf
  have htB := tbP (lf_ciB (Ni pE e mac) (limS mac)) hX hpB hNf
  have htC := tbP (lf_ciC (Ni pE e mac)) hX hpC hNf
  have htZ := tbP lf_nop2 hX (c := 1) (by simp [pcount_nop42]; omega) hNf
  have hQ : QI secBits pE pM e mac + 2 * LI secBits pE pM e mac + 30 ≤ PQI secBits pE pM * X ^ 2 := by
    have c1 := lin_le hX2' (le_refl (3 * LcE pE + 11))
    have c3 := lin_le hX2' (le_refl (tF pE.keyLen (w0 secBits pE pM)))
    have c4 := lin_le hX2' (le_refl (2 * ((w0 secBits pE pM).length + 6)))
    have c5 := lin_le hX2' (le_refl 62)
    have c6 := lin_le hX2' (le_refl 19)
    have hlim2 : 3 * limS mac ≤ 3 * X ^ 2 := by omega
    have hE2 : 4 * (Em e).time ≤ 4 * X ^ 2 := by omega
    have hZ7 : 1 * (2 * jf pE + 2 * 1 + 5) * X ^ 2 = (2 * jf pE + 7) * X ^ 2 := by ring
    rw [hZ7] at htZ
    calc _ ≤ (3 * LcE pE + 11) * X ^ 2 + jA pE * (2 * jf pE + 2 * jA pE + 5) * X ^ 2 + 1 * X ^ 2 +
          30 * X ^ 2 + jB pE * (2 * jf pE + 2 * jB pE + 5) * X ^ 2 + 19 * X ^ 2 +
          jC pE * (2 * jf pE + 2 * jC pE + 5) * X ^ 2 + (2 * jf pE + 7) * X ^ 2 +
          tF pE.keyLen (w0 secBits pE pM) * X ^ 2 + 2 * ((w0 secBits pE pM).length + 6) * X ^ 2 +
          4 * X ^ 2 + 62 * X ^ 2 := by
          unfold QI LI tciMain tcY takeTime queryTime ℓi
          omega
      _ = PQI secBits pE pM * X ^ 2 := by unfold PQI; ring
  have hk3 : 3 ^ (Em e).tapes ≤ X := (pow_tapes_le _).trans hSc
  have hk : (Em e).tapes ≤ X := (tapes_le _).trans hSc
  have hF := factor_le (HfI secBits pE pM e mac) (QI secBits pE pM e mac) (LI secBits pE pM e mac)
    (Em e).tapes X (PZI secBits pE pM) (PQI secBits pE pM) (by simp [mTapes]; ring) hX hk3 hk hZ hQ
  have h1 := InlineFwd.cost_fwdMachine_le (HfI secBits pE pM e mac) (Fetch.fetch A) []
    (QI secBits pE pM e mac) (LI secBits pE pM e mac)
  have h2 := Fetch.cost_fetch_le A
  unfold machCI
  calc _ ≤ (InlineFwd.fwdFactor0 (HfI secBits pE pM e mac) (QI secBits pE pM e mac)
        (LI secBits pE pM e mac) [].length * InlineFwd.wsFactor [].length) * (Fetch.fetch A).cost := h1
    _ ≤ ((18 * (360 * 3 ^ 51 * (PZI secBits pE pM + 4) * (PZI secBits pE pM + 226) +
          PQI secBits pE pM) + 1) * 6 * X ^ 6) * (111 * A.cost) := Nat.mul_le_mul hF h2
    _ = _ := by unfold KCI; ring

end CostCI2

end Foundations.EtMR
