import Definitions.Def_Foundations_SchnorrIDC_SimRuns

/-!
# Schnorr identification, eavesdropping: size and clock bounds of the simulator's routines

Generic bounds (for any machine block `Mc`) used for the inlining factor of the simulator wrapper
(Boneh–Shoup v0.6, Theorem 19.3): primitive counts of the view programs of
`Def_Foundations_SchnorrIDC_SimProgs`, the clock of the coin-drawing input program `pre0`
(`timeBound_coinsAt_le`), and the numbers of states of the routines `fR`, `zR`, `iR`
(`card_fR`, `card_zR`, `card_iR`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.SchnorrIDR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR

/-! ### Primitive counts -/

theorem pcount_fA (K J lim N : ℕ) : pcount (fA K J lim N) ≤ K + 2 * J + 5 * N + lim + 70 := by
  have := pcount_keepP [2, 29, 36]
  simp only [fA, pcount, DHM.pcount_dropN, pcount_moveN, pcount_frmN, DHM.pcount_emitW,
    List.length_replicate, pcount_nop42]
  omega

theorem pcount_fC (sf : Bool) : pcount (fC sf) ≤ 50 := by
  have := pcount_keepP [1, 2]
  cases sf <;> simp [fC, setF, pcount, pcount_nop42] <;> omega

theorem pcount_p4 (N : ℕ) : pcount (p4 N) ≤ 2 * N + 60 := by
  have := pcount_keepP [2]
  simp only [p4, pcount, pcount_moveN]
  omega

theorem pcount_post0 (w S N : ℕ) : pcount (post0 w S N) ≤ 4 * w + 4 * S + 5 * N + 70 := by
  have := pcount_keepP [1, 2]
  simp only [post0, pcount, pcount_moveN, pcount_frmN, pcount_nop42]
  omega

theorem pcount_rest0 (F N : ℕ) (pw : List Bool) :
    pcount (rest0 F N pw) ≤ 2 * pw.length + F + 7 * N + 70 := by
  have := pcount_keepP [2, 3, 40]
  simp only [rest0, pcount, DHM.pcount_emitW, DHM.pcount_dropN, pcount_moveN, pcount_frmN,
    Prog.length_frame]
  omega

theorem pcount_emitR (ℓ : ℕ) :
    pcount (NumberKit.emitW (4 : Fin 42) (List.replicate ℓ false)) = ℓ + 1 := by
  rw [DHM.pcount_emitW, List.length_replicate]

/-! ### The input program `pre0` -/

theorem size_coins : (coinsAt (3 : Fin 42) 4 5 6).size ≤ 1000 := by
  decide

theorem size_pre0 (ℓ F N : ℕ) (pw : List Bool) :
    (pre0 ℓ F N pw).size ≤ 60 * (ℓ + 1) + 1000 + 60 * pcount (rest0 F N pw) := by
  have h1 := size_le_pcount _ (DHM.lf_emitW (4 : Fin 42) (List.replicate ℓ false))
  have h2 := size_le_pcount _ (lf_rest0 F N pw)
  have h3 := size_coins
  rw [pcount_emitR] at h1
  simp only [pre0, Prog.size]
  omega

theorem tb_pre0 (ℓ F N : ℕ) (pw : List Bool) (L M : ℕ) (hL : L ≤ M) :
    Prog.timeBound (pre0 ℓ F N pw) L ≤ (ℓ + 1) * (2 * (M + (ℓ + 1)) + 5) +
      23 * (M + (ℓ + 1) + 1) ^ 2 +
      pcount (rest0 F N pw) * (2 * (2 * (M + (ℓ + 1)) + pcount (rest0 F N pw)) + 5) := by
  set e := NumberKit.emitW (4 : Fin 42) (List.replicate ℓ false)
  have he : pcount e = ℓ + 1 := pcount_emitR ℓ
  have h1 := Prog.timeBound_le_pcount e (DHM.lf_emitW _ _) L
  have h2 := Prog.lenBound_le_pcount e (DHM.lf_emitW _ _) L
  rw [he] at h1 h2
  set L1 := Prog.lenBound e L
  have h3 := timeBound_coinsAt_le (3 : Fin 42) 4 5 6 L1
  have h4 := lenBound_coinsAt_le (3 : Fin 42) 4 5 6 L1
  set L2 := Prog.lenBound (coinsAt (3 : Fin 42) 4 5 6) L1
  have h5 := Prog.timeBound_le_pcount _ (lf_rest0 F N pw) L2
  have e0 : Prog.timeBound (pre0 ℓ F N pw) L = Prog.timeBound e L +
      (Prog.timeBound (coinsAt (3 : Fin 42) 4 5 6) L1 + Prog.timeBound (rest0 F N pw) L2) := rfl
  rw [e0]
  have g1 : (ℓ + 1) * (2 * (L + (ℓ + 1)) + 5) ≤ (ℓ + 1) * (2 * (M + (ℓ + 1)) + 5) :=
    Nat.mul_le_mul_left _ (by omega)
  have g3 : 23 * (L1 + 1) ^ 2 ≤ 23 * (M + (ℓ + 1) + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have g5 : pcount (rest0 F N pw) * (2 * (L2 + pcount (rest0 F N pw)) + 5) ≤
      pcount (rest0 F N pw) * (2 * (2 * (M + (ℓ + 1)) + pcount (rest0 F N pw)) + 5) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem tbT_pre0 (ℓ F N : ℕ) (pw : List Bool) (B : ℕ) :
    Prog.timeBoundT (pre0 ℓ F N pw) (ℓB B) ≤ (ℓ + 1) * (2 * (B + (ℓ + 1)) + 5) +
      23 * (B + (ℓ + 1) + 1) ^ 2 +
      pcount (rest0 F N pw) * (2 * (2 * (B + (ℓ + 1)) + pcount (rest0 F N pw)) + 5) := by
  refine (Prog.timeBoundT_le_timeBound _ _).trans (tb_pre0 ℓ F N pw _ B ?_)
  exact Finset.sup_le fun i _ => le_rfl

/-! ### Numbers of states -/

section Card

variable (Mc : Machine)

theorem card_fR (op : Fin 3) (L K J lim N B : ℕ) (sf : Bool) :
    Fintype.card (fR Mc op L K J lim N B sf).State ≤ 2 * L + 40 + (fA K J lim N).size +
      (fC sf).size + (Prog.nop (2 : Fin 42)).size := by
  unfold fR
  rw [states_fwdF]
  simp only [Nat.card_sum, natCard_option', natCard_prog, natCard_QTS]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_prod, Fintype.card_option,
    Fintype.card_sum]
  have : Fintype.card MultiTapeTM.MarkWorkState = 2 := rfl
  have : Fintype.card MultiTapeTM.RewindWorkState = 2 := rfl
  have : Fintype.card MultiTapeTM.RewindState = 2 := rfl
  omega

theorem card_zR (ℓ F N : ℕ) (pw : List Bool) (w S B : ℕ) :
    Fintype.card (zR Mc ℓ F N pw w S B).State ≤ (pre0 ℓ F N pw).size + machStates Mc +
      (post0 w S N).size := by
  unfold zR
  rw [states_fwdF]
  rw [Nat.card_sum, Nat.card_sum, natCard_prog, natCard_prog, natCard_machPhase]

theorem card_iR (L N B : ℕ) :
    Fintype.card (iR Mc L N B).State ≤ 2 * L + 10 + (p4 N).size := by
  unfold iR
  rw [states_fwdF]
  rw [Nat.card_sum, natCard_takePhase, natCard_prog]

end Card

end Foundations.SchnorrIDR
