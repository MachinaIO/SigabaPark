import Definitions.Def_Foundations_HashSign_SMain

/-!
# Hash-and-sign (Theorem 13.1): generic cost bounds for the signature adversary `B_S`

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). Generic bounds used for the cost of `B_S`
(`Def_Foundations_HashSign_SCost`):

* **`factor_gen`**: the cost factor `fwdFactor0 Hf Q L l · wsFactor l` of the forwarding inliner
  (`Def_Foundations_InlineForward`) is at most `factK ops ops' c · Y^20` as soon as the total number
  of states of the routines, `Q`, `L`, `l`, `m` and `3^m` are at most `c · Y^4`;
* **`card_gR`**: the number of states of the generic routine `gR`
  (`Def_Foundations_HashSign_SRoutine`): `2 L + 10` (prefix) + the sizes of its programs +
  `machStates M` + `14`;
* `tb_le`: the clock of a loop-free program from its primitive count.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignS

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.SchnorrIDR NumberKit SigabaNeo.Inline

/-- The constant of the generic factor bound. -/
def factK (ops ops' c : ℕ) : ℕ :=
  (InlineFwd.chanFactor ops' * (360 * 3 ^ (2 * ops + 2) * c * (10 * ops + c + 5) *
    (8 * ops + 22 + 4 * c + (10 * ops + c + 1)) + 3 * c + 4 * ops + 22) + 2 * c + 1) *
    ((2 * c + 2) * (2 * c + 3))

theorem size_le_self'' (n : ℕ) : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

/-- **The generic bound of the forwarding inliner's cost factor.** -/
theorem factor_gen {ops ops' m : ℕ} (Hf : Fin ops → Relay.FwdRoutine (m + 3) ops') (Q L l c Y : ℕ)
    (hY : 1 ≤ Y) (hZ : ∑ o, Fintype.card (Hf o).State ≤ c * Y ^ 4) (hQ : Q ≤ c * Y ^ 4)
    (hL : L ≤ c * Y ^ 4) (hl : l ≤ c) (hm : 3 ^ m ≤ c * Y ^ 4) :
    InlineFwd.fwdFactor0 Hf Q L l * InlineFwd.wsFactor l ≤ factK ops ops' c * Y ^ 20 := by
  have hY4 : 1 ≤ Y ^ 4 := Nat.one_le_pow _ _ hY
  have hst : ∀ o, (InlineFwd.H₀ Hf o).states = Fintype.card (Hf o).State + 1 := fun o => by
    show Fintype.card (Option (Hf o).State) = _
    exact Fintype.card_option
  set Z := 1 + ∑ o, (9 + (InlineFwd.H₀ Hf o).states) with hZdef
  have hZe : Z = 1 + 10 * ops + ∑ o, Fintype.card (Hf o).State := by
    rw [hZdef]; simp only [hst]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp; ring
  have hZb : Z ≤ (10 * ops + c + 1) * Y ^ 4 := by rw [hZe]; nlinarith
  have hmm : m ≤ c * Y ^ 4 := (Nat.lt_pow_self (by norm_num : 1 < 3)).le.trans hm
  have hD : linDescFactor (InlineFwd.H₀ Hf) ≤
      360 * 3 ^ (2 * ops + 2) * c * (10 * ops + c + 5) *
        (8 * ops + 22 + 4 * c + (10 * ops + c + 1)) * Y ^ 12 := by
    unfold linDescFactor
    simp only [← hZdef]
    have hs := size_le_self'' Z
    have e1 : 3 ^ (2 * ops + 2 + m) = 3 ^ (2 * ops + 2) * 3 ^ m := pow_add _ _ _
    rw [e1]
    have h2 : Z + 4 ≤ (10 * ops + c + 5) * Y ^ 4 := by nlinarith
    have h3 : 4 * (2 * ops + 2 + m) + 14 + Nat.size Z ≤
        (8 * ops + 22 + 4 * c + (10 * ops + c + 1)) * Y ^ 4 := by nlinarith
    calc 360 * (3 ^ (2 * ops + 2) * 3 ^ m) * (Z + 4) * (4 * (2 * ops + 2 + m) + 14 + Nat.size Z)
        ≤ 360 * (3 ^ (2 * ops + 2) * (c * Y ^ 4)) * ((10 * ops + c + 5) * Y ^ 4) *
          ((8 * ops + 22 + 4 * c + (10 * ops + c + 1)) * Y ^ 4) := by gcongr
      _ = _ := by ring
  have hY12 : Y ^ 4 ≤ Y ^ 12 := Nat.pow_le_pow_right hY (by norm_num)
  have hlin : linFactor (InlineFwd.H₀ Hf) Q L ≤
      (360 * 3 ^ (2 * ops + 2) * c * (10 * ops + c + 5) *
        (8 * ops + 22 + 4 * c + (10 * ops + c + 1)) + 3 * c + 4 * ops + 22) * Y ^ 12 := by
    unfold linFactor
    have h1 : 1 ≤ Y ^ 12 := Nat.one_le_pow _ _ hY
    nlinarith
  have hf : InlineFwd.fwdFactor0 Hf Q L l ≤
      (InlineFwd.chanFactor ops' * (360 * 3 ^ (2 * ops + 2) * c * (10 * ops + c + 5) *
        (8 * ops + 22 + 4 * c + (10 * ops + c + 1)) + 3 * c + 4 * ops + 22) + 2 * c + 1) *
        Y ^ 12 := by
    unfold InlineFwd.fwdFactor0
    have h1 : 1 ≤ Y ^ 12 := Nat.one_le_pow _ _ hY
    have := Nat.mul_le_mul_left (InlineFwd.chanFactor ops') hlin
    nlinarith
  have hw : InlineFwd.wsFactor l ≤ ((2 * c + 2) * (2 * c + 3)) * Y ^ 8 := by
    unfold InlineFwd.wsFactor
    have hs := size_le_self'' (2 * l + 1)
    have h1 : 1 ≤ Y ^ 8 := Nat.one_le_pow _ _ hY
    calc (2 * l + 2) * (Nat.size (2 * l + 1) + 2) ≤ (2 * c + 2) * (2 * c + 3) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ h1
  calc InlineFwd.fwdFactor0 Hf Q L l * InlineFwd.wsFactor l
      ≤ (_ * Y ^ 12) * (((2 * c + 2) * (2 * c + 3)) * Y ^ 8) := Nat.mul_le_mul hf hw
    _ = factK ops ops' c * Y ^ 20 := by unfold factK; ring

/-- **The number of states of the generic routine.** -/
theorem card_gR (Mc M : Machine) (h : M.tapes ≤ Mc.tapes) (L lim : ℕ) (P1 P2 P3 : Prog 42)
    (B Bq : ℕ) :
    Fintype.card (gR Mc M h L lim P1 P2 P3 B Bq).State =
      (2 * L + 10) + (P1.size + (machStates M + (P2.size + (1 + ((12 + P3.size) +
        (Prog.nop (2 : Fin 42)).size))))) := by
  unfold gR
  rw [states_fwdF]
  rw [Nat.card_sum, natCard_takePhase, Nat.card_sum, natCard_prog, Nat.card_sum, natCard_machPhase,
    Nat.card_sum, natCard_prog, natCard_option', Nat.card_sum, Nat.card_sum, natCard_queryPhase,
    natCard_prog, natCard_prog]
  omega

/-- The clock of a loop-free program from its primitive count. -/
theorem tb_le (p : Prog 42) (hp : p.LoopFree) (B : ℕ) :
    Prog.timeBoundT p (ℓB B) ≤ pcount p * (2 * (B + pcount p) + 5) :=
  Prog.timeBoundT_le_pcount p hp _ (fun _ => le_rfl)

end Foundations.HashSignS
