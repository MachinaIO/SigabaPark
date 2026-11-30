import Definitions.Def_Foundations_CW_RedFinal

/-!
# The cost of the Carter–Wegman PRF adversary

`machB A` (`Def_Foundations_CW_RedFinal`) is three layers around `A`: the inner forwarding layer
(signing routine, no hash machine), the relay (a fixed finite-state specification), `fetch`, and
the outer forwarding layer (the evaluation routine, which runs the hash machine). The first three
multiply `cost A` by a factor `KL` depending only on the MAC's and the PRF's parameters
(`InlineFwd.cost_fwdMachine_le`, `cost_relay_le`, `Fetch.cost_fetch_le`); the outer layer by a
factor at most `KE · X^6`, `X = UHF.cost H` (`factor_le` of `Def_Foundations_EtM_RedCost`, as for
the EtM reductions). **`cost_machB_le`**: `cost B ≤ KB · (UHF.cost H + 1)^6 · cost A`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.CWR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.Relay

section Cost

variable (pM : MAC.Params) (pF : PRF.Params) (hashKeyLen : ℕ) (eps : ℚ) (hImpl : Impl UHF.sig)

/-- **The factor of the inner layers**: depends only on `pM`, `pF`. -/
noncomputable def KL : ℕ :=
  111 * relayFactor (spec pM pF) (w0M pM).length pF.outLen *
    (InlineFwd.fwdFactor0 (HfS pM pF) (tsgMain pM pF) (LS pF) 0 * InlineFwd.wsFactor 0)

theorem cost_inner_le (A : Machine 1) :
    (Fetch.fetch (Rl pM pF A)).cost ≤ KL pM pF * A.cost := by
  have h1 := Fetch.cost_fetch_le (Rl pM pF A)
  have h2 := cost_relay_le (spec pM pF) (L1 pM pF A) (w0M pM) pF.outLen
  have h3 := InlineFwd.cost_fwdMachine_le (HfS pM pF) A [] (tsgMain pM pF) (LS pF)
  unfold Rl at h1
  unfold L1 at h2
  unfold KL
  calc _ ≤ 111 * (relayFactor (spec pM pF) (w0M pM).length pF.outLen *
        (InlineFwd.fwdMachine (HfS pM pF) A [] (tsgMain pM pF) (LS pF)).cost) :=
        h1.trans (Nat.mul_le_mul_left _ h2)
    _ ≤ 111 * (relayFactor (spec pM pF) (w0M pM).length pF.outLen *
        ((InlineFwd.fwdFactor0 (HfS pM pF) (tsgMain pM pF) (LS pF) [].length *
          InlineFwd.wsFactor [].length) * A.cost)) := by gcongr
    _ = _ := by simp only [List.length_nil]; ring

theorem card_HfE0 : Fintype.card (HfE pM pF hashKeyLen eps hImpl 0).State ≤
    2 * LqE pM pF + 40 + (eA (Ne pM pF hashKeyLen eps hImpl) pF.inLen
      (pwH pM pF hashKeyLen eps)).size + (evB (Ne pM pF hashKeyLen eps hImpl) pF.outLen).size +
      machStates (Hm hImpl) + (eC pF.outLen).size + (Prog.nop (2 : Fin 42)).size := by
  simp only [HfE, if_true]
  rw [states_fwdF]
  simp only [Nat.card_sum, natCard_option', natCard_prog, natCard_QTS, natCard_clearListState,
    List.length_finRange]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_prod, Fintype.card_option]
  unfold machStates
  have : Fintype.card MultiTapeTM.MarkWorkState = 2 := rfl
  have : Fintype.card MultiTapeTM.RewindWorkState = 2 := rfl
  have : Fintype.card MultiTapeTM.RewindState = 2 := rfl
  omega

theorem card_HfE1 : Fintype.card (HfE pM pF hashKeyLen eps hImpl 1).State =
    (fetchP hashKeyLen []).size := by
  simp only [HfE, show (1 : Fin 2) ≠ 0 by decide, if_false]
  rw [states_fwdF]
  exact natCard_prog _

theorem hcost_le : (Hm hImpl).cost ≤ UHF.cost hImpl := by
  show (hImpl.machine UHF.Alg.hash).cost ≤ _
  unfold Machine.cost UHF.cost; omega

theorem X_ge1 : 1 ≤ UHF.cost hImpl := (Hm hImpl).one_le_cost.trans (hcost_le hImpl)

theorem Hmtime_le : (Hm hImpl).time ≤ UHF.cost hImpl :=
  (time_le_cost _).trans (hcost_le hImpl)

/-- The constant part of `Ne`. -/
def PnE : ℕ := LqE pM pF + pF.outLen + hashKeyLen + (pwH pM pF hashKeyLen eps).length + 4

theorem Ne_le : Ne pM pF hashKeyLen eps hImpl ≤ PnE pM pF hashKeyLen eps * UHF.cost hImpl := by
  have h1 := Hmtime_le hImpl; have hX := X_ge1 hImpl
  unfold Ne PnE
  nlinarith

noncomputable def iA : ℕ := 10 * PnE pM pF hashKeyLen eps + 2 * pF.inLen +
  2 * (pwH pM pF hashKeyLen eps).length + 70
noncomputable def iB : ℕ := 30 * PnE pM pF hashKeyLen eps + pF.outLen + 100
noncomputable def iC : ℕ := 10 * pF.outLen + 60
noncomputable def iF : ℕ := 4 * PnE pM pF hashKeyLen eps + 8

noncomputable def PZE : ℕ := 21 + (fetchP hashKeyLen []).size + 2 * LqE pM pF + 40 +
  60 * (iA pM pF hashKeyLen eps + iB pM pF hashKeyLen eps + iC pF) + 20 +
  (Prog.nop (2 : Fin 42)).size

noncomputable def PQE : ℕ := (3 * LqE pM pF + 11) +
  iA pM pF hashKeyLen eps * (2 * iF pM pF hashKeyLen eps + 2 * iA pM pF hashKeyLen eps + 5) + 1 +
  30 + iB pM pF hashKeyLen eps * (2 * iF pM pF hashKeyLen eps + 2 * iB pM pF hashKeyLen eps + 5) +
  (4 * PnE pM pF hashKeyLen eps + 3 * pF.outLen + 12) +
  iC pF * (2 * iF pM pF hashKeyLen eps + 2 * iC pF + 5) + (2 * iF pM pF hashKeyLen eps + 7) +
  tF hashKeyLen [] + 2 * (pF.outLen + 1) + 32

/-- **The cost factor of `B_F`.** -/
noncomputable def KB : ℕ :=
  ((18 * (360 * 3 ^ 51 * (PZE pM pF hashKeyLen eps + 4) * (PZE pM pF hashKeyLen eps + 226) +
    PQE pM pF hashKeyLen eps) + 1) * 6) * KL pM pF

/-- **The cost of `B_F`**: `≤ KB · (UHF.cost H + 1)^6 · cost A`. -/
theorem cost_machB_le (A : Machine 1) :
    (machB pM pF hashKeyLen eps hImpl A).cost ≤
      KB pM pF hashKeyLen eps * (UHF.cost hImpl + 1) ^ 6 * A.cost := by
  set X := UHF.cost hImpl with hXdef
  have hX : 1 ≤ X := X_ge1 hImpl
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have hX2' : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have hNc : Ne pM pF hashKeyLen eps hImpl ≤ PnE pM pF hashKeyLen eps * X := Ne_le pM pF hashKeyLen eps hImpl
  have hNf : 4 * Ne pM pF hashKeyLen eps hImpl + 8 ≤ iF pM pF hashKeyLen eps * X := by
    have h1 := lin_le hX (le_refl 8)
    calc _ ≤ 4 * (PnE pM pF hashKeyLen eps * X) + 8 * X := by omega
      _ = iF pM pF hashKeyLen eps * X := by unfold iF; ring
  have hpA : pcount (eA (Ne pM pF hashKeyLen eps hImpl) pF.inLen (pwH pM pF hashKeyLen eps)) ≤
      iA pM pF hashKeyLen eps * X := by
    have h := pcount_eA (Ne pM pF hashKeyLen eps hImpl) pF.inLen (pwH pM pF hashKeyLen eps)
    have h1 := lin_le hX (le_refl (2 * pF.inLen + 2 * (pwH pM pF hashKeyLen eps).length + 70))
    calc _ ≤ 10 * (PnE pM pF hashKeyLen eps * X) +
          (2 * pF.inLen + 2 * (pwH pM pF hashKeyLen eps).length + 70) * X := by omega
      _ = iA pM pF hashKeyLen eps * X := by unfold iA; ring
  have hpB : pcount (evB (Ne pM pF hashKeyLen eps hImpl) pF.outLen) ≤ iB pM pF hashKeyLen eps * X := by
    have h := pcount_eB (Ne pM pF hashKeyLen eps hImpl) pF.outLen
    have h1 := lin_le hX (le_refl (pF.outLen + 100))
    calc _ ≤ 30 * (PnE pM pF hashKeyLen eps * X) + (pF.outLen + 100) * X := by omega
      _ = iB pM pF hashKeyLen eps * X := by unfold iB; ring
  have hpC : pcount (eC pF.outLen) ≤ iC pF * X := by
    have h := pcount_eC pF.outLen
    exact lin_le hX (by unfold iC; omega)
  have hcost := (Hm hImpl).one_le_cost
  have hSc : (Hm hImpl).cost ≤ X := hcost_le hImpl
  have hmS : machStates (Hm hImpl) ≤ 20 * X ^ 2 :=
    (machStates_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSc 2))
  have hmT : machTime (Hm hImpl) ≤ 30 * X ^ 2 :=
    (machTime_le _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSc 2))
  have hc0 := card_HfE0 pM pF hashKeyLen eps hImpl
  have hc1 := card_HfE1 pM pF hashKeyLen eps hImpl
  have hsA := sizeP (lf_eA _ _ _) hpA
  have hsB := sizeP (lf_eB _ _) hpB
  have hsC := sizeP (lf_eC _) hpC
  have hZ : 1 + ∑ o, (9 + (Fintype.card (HfE pM pF hashKeyLen eps hImpl o).State + 1)) ≤
      PZE pM pF hashKeyLen eps * X ^ 2 := by
    rw [Fin.sum_univ_two, hc1]
    have e1 := lin_le hX2' (le_refl (21 + (fetchP hashKeyLen []).size + 2 * LqE pM pF + 40 +
      (Prog.nop (2 : Fin 42)).size))
    have e2 : 60 * iA pM pF hashKeyLen eps * X ≤ 60 * iA pM pF hashKeyLen eps * X ^ 2 :=
      Nat.mul_le_mul_left _ hX2
    have e3 : 60 * iB pM pF hashKeyLen eps * X ≤ 60 * iB pM pF hashKeyLen eps * X ^ 2 :=
      Nat.mul_le_mul_left _ hX2
    have e4 : 60 * iC pF * X ≤ 60 * iC pF * X ^ 2 := Nat.mul_le_mul_left _ hX2
    calc _ ≤ (21 + (fetchP hashKeyLen []).size + 2 * LqE pM pF + 40 +
          (Prog.nop (2 : Fin 42)).size) * X ^ 2 + 60 * iA pM pF hashKeyLen eps * X ^ 2 +
          60 * iB pM pF hashKeyLen eps * X ^ 2 + 60 * iC pF * X ^ 2 + 20 * X ^ 2 := by omega
      _ = PZE pM pF hashKeyLen eps * X ^ 2 := by unfold PZE; ring
  have htA := tbP (lf_eA (Ne pM pF hashKeyLen eps hImpl) pF.inLen (pwH pM pF hashKeyLen eps)) hX
    hpA hNf
  have htB := tbP (lf_eB (Ne pM pF hashKeyLen eps hImpl) pF.outLen) hX hpB hNf
  have htC := tbP (lf_eC pF.outLen) hX hpC hNf
  have htZ := tbP lf_nop2 hX (c := 1) (by simp [pcount_nop42]; omega) hNf
  have hQ : QE pM pF hashKeyLen eps hImpl + 2 * LE pF + 30 ≤ PQE pM pF hashKeyLen eps * X ^ 2 := by
    have c1 := lin_le hX2' (le_refl (3 * LqE pM pF + 11))
    have c3 := lin_le hX2' (le_refl (tF hashKeyLen []))
    have c4 := lin_le hX2' (le_refl (2 * (pF.outLen + 1)))
    have c5 := lin_le hX2' (le_refl 32)
    have c6 := lin_le hX2' (le_refl (3 * pF.outLen + 12))
    have hq4 : 4 * Ne pM pF hashKeyLen eps hImpl ≤ 4 * PnE pM pF hashKeyLen eps * X ^ 2 := by
      have := Nat.mul_le_mul_left (PnE pM pF hashKeyLen eps) hX2
      nlinarith
    have hZ7 : 1 * (2 * iF pM pF hashKeyLen eps + 2 * 1 + 5) * X ^ 2 =
        (2 * iF pM pF hashKeyLen eps + 7) * X ^ 2 := by ring
    rw [hZ7] at htZ
    calc _ ≤ (3 * LqE pM pF + 11) * X ^ 2 +
          iA pM pF hashKeyLen eps * (2 * iF pM pF hashKeyLen eps + 2 * iA pM pF hashKeyLen eps + 5) *
            X ^ 2 + 1 * X ^ 2 + 30 * X ^ 2 +
          iB pM pF hashKeyLen eps * (2 * iF pM pF hashKeyLen eps + 2 * iB pM pF hashKeyLen eps + 5) *
            X ^ 2 + (4 * PnE pM pF hashKeyLen eps * X ^ 2 + (3 * pF.outLen + 12) * X ^ 2) +
          iC pF * (2 * iF pM pF hashKeyLen eps + 2 * iC pF + 5) * X ^ 2 +
          (2 * iF pM pF hashKeyLen eps + 7) * X ^ 2 + tF hashKeyLen [] * X ^ 2 +
          2 * (pF.outLen + 1) * X ^ 2 + 32 * X ^ 2 := by
          unfold QE LE tevMain tgY takeTime queryTime ℓe
          omega
      _ = PQE pM pF hashKeyLen eps * X ^ 2 := by unfold PQE; ring
  have hk3 : 3 ^ (Hm hImpl).tapes ≤ X := (pow_tapes_le _).trans hSc
  have hk : (Hm hImpl).tapes ≤ X := (tapes_le _).trans hSc
  have hF := factor_le (HfE pM pF hashKeyLen eps hImpl) (QE pM pF hashKeyLen eps hImpl) (LE pF)
    (Hm hImpl).tapes X (PZE pM pF hashKeyLen eps) (PQE pM pF hashKeyLen eps)
    (by simp [mTapes]; ring) hX hk3 hk hZ hQ
  have h1 := InlineFwd.cost_fwdMachine_le (HfE pM pF hashKeyLen eps hImpl) (Fetch.fetch (Rl pM pF A))
    [] (QE pM pF hashKeyLen eps hImpl) (LE pF)
  have h2 := cost_inner_le pM pF A
  have h6 : X ^ 6 ≤ (X + 1) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  unfold machB
  calc _ ≤ (InlineFwd.fwdFactor0 (HfE pM pF hashKeyLen eps hImpl) (QE pM pF hashKeyLen eps hImpl)
        (LE pF) [].length * InlineFwd.wsFactor [].length) * (Fetch.fetch (Rl pM pF A)).cost := h1
    _ ≤ ((18 * (360 * 3 ^ 51 * (PZE pM pF hashKeyLen eps + 4) * (PZE pM pF hashKeyLen eps + 226) +
          PQE pM pF hashKeyLen eps) + 1) * 6 * X ^ 6) * (KL pM pF * A.cost) := Nat.mul_le_mul hF h2
    _ ≤ ((18 * (360 * 3 ^ 51 * (PZE pM pF hashKeyLen eps + 4) * (PZE pM pF hashKeyLen eps + 226) +
          PQE pM pF hashKeyLen eps) + 1) * 6 * (X + 1) ^ 6) * (KL pM pF * A.cost) := by gcongr
    _ = _ := by unfold KB; ring

/-- **The reduction of Theorem 7.9 exists**, with the law and a cost polynomial in the hash's. -/
theorem reduction_exists_poly :
    ∃ R e : ℕ, ∀ (hImpl : Impl UHF.sig) (A : Machine 1), ∃ B : Machine 1,
      CarterWegman.ReductionLaw pM (CarterWegman.dufParams pM pF hashKeyLen eps) pF hImpl A B ∧
        B.cost ≤ R * (UHF.cost hImpl + 1) ^ e * A.cost :=
  ⟨KB pM pF hashKeyLen eps, 6, fun hImpl A => ⟨machB pM pF hashKeyLen eps hImpl A,
    reductionLaw_machB pM pF hashKeyLen eps hImpl A, cost_machB_le pM pF hashKeyLen eps hImpl A⟩⟩

end Cost

end Foundations.CWR
