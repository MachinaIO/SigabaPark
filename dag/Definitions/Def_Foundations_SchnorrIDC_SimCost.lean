import Definitions.Def_Foundations_SchnorrIDC_SimCostKit

/-!
# Schnorr identification, eavesdropping: the inlining factor of the simulator's routines, and the
# routines' existence

Boneh–Shoup (v0.6), Theorem 19.3 (p. 761). The inlining factor of the five routines `HfS`
(`Def_Foundations_SchnorrIDC_SimRoutines`):

`fwdFactor0 HfS QS lAns 1 · wsFactor 1 ≤ KS · Y^6`, `Y = cost(McS) + X`, `X = w + ℓ + t + λ + 1`
(`factor_S`), as in `Def_Foundations_EtM_RedCost`: `3^m ≤ 3^57 Y^2` (`m = 45 + 2 · tapes(McS)`),
the numbers of states `≤ PZS · Y^2` (the machine phase `≤ 20 cost^2`, the programs linear in
`Y`), the clocks `≤ PQS · Y^2` (the coin loop `≤ 23 (L+1)^2`). With `cost(McS) ≤ costC X^4`
(`SchnorrImpl.cost_le`, Sigma parameters `(0, ℓ)`), `Y ≤ (costC + 1) X^4`, so the factor is at most
`KS (costC + 1)^6 X^24`.

**`simRoutines_exist_proof`**: the content of the open node
`Foundations.SchnorrID.simRoutines_exist`, with `Kr = KS (costC + 1)^6`, `er = 24`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.SchnorrIDR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.InlineFwd DLog

/-! ### The factor of the forwarding inliner with five channels -/

/-- **The factor of the forwarding inliner** with five channels, three host channels, one bit of
initial state and `m = 45 + 2k` scratch tapes. -/
theorem factor_le5 {m : ℕ} (Hf : Fin 5 → Relay.FwdRoutine (m + 3) 3) (Q L k Y PZ PQ : ℕ)
    (hm : m = 45 + 2 * k) (hY : 1 ≤ Y) (h3k : 3 ^ k ≤ Y) (hk : k ≤ Y)
    (hZ : 1 + ∑ o, (9 + (Fintype.card (Hf o).State + 1)) ≤ PZ * Y ^ 2)
    (hQ : Q + 2 * L + 42 ≤ PQ * Y ^ 2) :
    fwdFactor0 Hf Q L 1 * wsFactor 1 ≤
      (405 * (360 * 3 ^ 57 * (PZ + 4) * (PZ + 250) + PQ) + 3) * 16 * Y ^ 6 := by
  set Z := 1 + ∑ o, (9 + (Fintype.card (Hf o).State + 1)) with hZdef
  have hst : ∀ o, (H₀ Hf o).states = Fintype.card (Hf o).State + 1 := fun o => by
    show Fintype.card (Option (Hf o).State) = _
    exact Fintype.card_option
  have hZ' : (1 + ∑ o, (9 + (H₀ Hf o).states)) = Z := by simp only [hst, hZdef]
  have hY2 : 1 ≤ Y ^ 2 := Nat.one_le_pow _ _ hY
  have hY6 : Y ^ 2 ≤ Y ^ 6 := Nat.pow_le_pow_right hY (by norm_num)
  have h1 : 3 ^ (2 * 5 + 2 + m) ≤ 3 ^ 57 * Y ^ 2 := by
    rw [hm, show 2 * 5 + 2 + (45 + 2 * k) = 57 + 2 * k by ring, pow_add, pow_mul']
    refine Nat.mul_le_mul_left _ ?_
    have := Nat.mul_le_mul h3k h3k
    calc (3 ^ k) ^ 2 = 3 ^ k * 3 ^ k := sq _
      _ ≤ Y * Y := this
      _ = Y ^ 2 := (sq Y).symm
  have h2 : Z + 4 ≤ (PZ + 4) * Y ^ 2 := by nlinarith
  have hsz := EtMR.size_le_self' Z
  have h3 : 4 * (2 * 5 + 2 + m) + 14 + Nat.size Z ≤ (PZ + 250) * Y ^ 2 := by
    have hkY : k ≤ Y ^ 2 := hk.trans (by nlinarith)
    rw [hm]; nlinarith
  have hD : linDescFactor (H₀ Hf) ≤ 360 * 3 ^ 57 * (PZ + 4) * (PZ + 250) * Y ^ 6 := by
    unfold linDescFactor
    simp only [hZ']
    calc 360 * 3 ^ (2 * 5 + 2 + m) * (Z + 4) * (4 * (2 * 5 + 2 + m) + 14 + Nat.size Z)
        ≤ 360 * (3 ^ 57 * Y ^ 2) * ((PZ + 4) * Y ^ 2) * ((PZ + 250) * Y ^ 2) := by gcongr
      _ = 360 * 3 ^ 57 * (PZ + 4) * (PZ + 250) * Y ^ 6 := by ring
  have hs3 : Nat.size 3 = 2 :=
    le_antisymm (Nat.size_le.mpr (by norm_num)) (Nat.lt_size.mpr (by norm_num))
  have hc : chanFactor 3 = 405 := by simp [chanFactor, hs3]
  have hw : wsFactor 1 = 16 := by simp [wsFactor, hs3]
  unfold fwdFactor0 linFactor
  rw [hc, hw]
  have hQ6 : Q + 2 * L + 4 * 5 + 22 ≤ PQ * Y ^ 6 := by
    have := Nat.mul_le_mul_left PQ hY6; omega
  have h16 : 1 ≤ Y ^ 6 := Nat.one_le_pow _ _ hY
  calc (405 * (linDescFactor (H₀ Hf) + (Q + 2 * L + 4 * 5 + 22)) + (2 * 1 + 1)) * 16
      ≤ (405 * (360 * 3 ^ 57 * (PZ + 4) * (PZ + 250) * Y ^ 6 + PQ * Y ^ 6) + 3 * Y ^ 6) * 16 := by
        gcongr; omega
    _ = (405 * (360 * 3 ^ 57 * (PZ + 4) * (PZ + 250) + PQ) + 3) * 16 * Y ^ 6 := by ring

/-! ### Arithmetic helpers -/

theorem mul_le_sq {a b c d Y : ℕ} (ha : a ≤ c * Y) (hb : b ≤ d * Y) : a * b ≤ c * d * Y ^ 2 :=
  (Nat.mul_le_mul ha hb).trans (le_of_eq (by ring))

theorem tbB {p : Prog 42} (hp : p.LoopFree) {B c f X : ℕ} (hX : 1 ≤ X) (h1 : pcount p ≤ c * X)
    (h2 : B ≤ f * X) : Prog.timeBoundT p (ℓB B) ≤ c * (2 * f + 2 * c + 5) * X ^ 2 :=
  tbP hp hX h1 h2

theorem lin_le_sq {a c Y : ℕ} (hY : 1 ≤ Y) (h : a ≤ c * Y) : a ≤ c * Y ^ 2 :=
  h.trans (Nat.mul_le_mul_left _ (by nlinarith))

/-! ### The parameters -/

section Params

variable {P : ZpParams} {p : ID.Params} {ℓ t : ℕ}

theorem SS_le (hv : P.Valid) : SS P ≤ P.width := by
  rw [SS, SchnorrM.SchnorrImpl.length_sc]; exact SchnorrM.SchnorrImpl.Sw_le hv

theorem kFin_eq : SchnorrID.kFin P = 2 * SS P + 2 := by
  rw [SchnorrID.kFin, SchnorrID.length_encodeTuple2]; simp [unary, SS]

theorem pwS_len : 2 * (pwS P ℓ).length + 1 = 4 * ℓ + 24 * P.width + 19 := by
  rw [show pwS P ℓ = SchnorrM.SchnorrImpl.pw P (pS ℓ) from rfl]
  have h := SchnorrM.SchnorrImpl.Fpw_eq (P := P) (pS ℓ)
  rw [SchnorrM.SchnorrImpl.Fpw, Prog.length_frame] at h
  have e2 : (pS ℓ).secBits = 0 := rfl
  have e3 : (pS ℓ).chalLen = ℓ := rfl
  rw [e2, e3] at h
  omega

theorem FS_eq : FS p = 4 * p.secBits + 3 := by
  simp [FS, ID.paramsWord, Prog.length_frame, Prog.encodeTuple_cons, Prog.encodeTuple_nil, unary]
  ring

theorem McS_cost_le (hv : P.Valid) :
    (McS P ℓ t).cost ≤ SchnorrM.SchnorrImpl.costC * (P.width + ℓ + t + p.secBits + 1) ^ 4 := by
  have h1 : (McS P ℓ t).cost ≤ SigmaProtocol.cost (SchnorrM.SchnorrImpl.impl P (pS ℓ) t) := by
    unfold SigmaProtocol.cost
    exact Finset.single_le_sum (f := fun a => ((SchnorrM.SchnorrImpl.impl P (pS ℓ) t).machine a).time +
      ((SchnorrM.SchnorrImpl.impl P (pS ℓ) t).machine a).descLen) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ SigmaProtocol.Alg.simulate)
  have h2 := SchnorrM.SchnorrImpl.cost_le (pS ℓ) t hv
  have h3 : P.width + t + (pS ℓ).secBits + (pS ℓ).chalLen + 1 ≤ P.width + ℓ + t + p.secBits + 1 := by
    simp [pS]; omega
  exact h1.trans (h2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 4)))

end Params

/-! ### The factor of the simulator's routines -/

section Factor

variable {P : ZpParams} {p : ID.Params} {ℓ t : ℕ}

/-- The constant of the factor in `Y`. -/
def PZS : ℕ := 400000
def PQS : ℕ := 10000000
def KS : ℕ := (405 * (360 * 3 ^ 57 * (PZS + 4) * (PZS + 250) + PQS) + 3) * 16

/-- **The inlining factor of the simulator's routines** in `Y = cost(McS) + X`. -/
theorem factor_S (hv : P.Valid) :
    fwdFactor0 (HfS P p ℓ t) (QS P p ℓ t) (SchnorrID.lAns P ℓ) 1 * wsFactor 1 ≤
      KS * ((McS P ℓ t).cost + (P.width + ℓ + t + p.secBits + 1)) ^ 6 := by
  set Mc := McS P ℓ t with hMc
  set X := P.width + ℓ + t + p.secBits + 1 with hX
  set Y := Mc.cost + X with hYd
  have hX1 : 1 ≤ X := by omega
  have hY1 : 1 ≤ Y := by omega
  have hXY : X ≤ Y := by omega
  have hY2 : Y ≤ Y ^ 2 := by nlinarith
  have hcY : Mc.cost ≤ Y := by omega
  have htY : Mc.time ≤ Y := (time_le_cost Mc).trans hcY
  have hkY : Mc.tapes ≤ Y := (tapes_le Mc).trans hcY
  have h3k : 3 ^ Mc.tapes ≤ Y := (pow_tapes_le Mc).trans hcY
  -- the parameters
  have hS := SS_le hv
  have hnIn := SchnorrID.nIn_val (P := P) p
  have hkF := kFin_eq (P := P)
  have hpw := pwS_len (P := P) (ℓ := ℓ)
  have hF := FS_eq (p := p)
  have hlA : SchnorrID.lAns P ℓ = 2 * P.width + 2 * ℓ + 2 * SS P + 4 := rfl
  have hN : NS P p ℓ ≤ 30 * Y := by simp only [NS]; omega
  have hNs : NsS P p ≤ 12 * Y := by simp only [NsS]; omega
  have hB : BS P p ℓ t ≤ 150 * Y := by simp only [BS, ← hMc]; omega
  have hB' : BS P p ℓ t ≤ 150 * Y := hB
  -- the programs
  have pA1 := pcount_fA 1 0 (SchnorrID.lAns P ℓ) (NS P p ℓ)
  have pA2 := pcount_fA (P.width + 1) (P.width + 1) (SchnorrID.lAns P ℓ) (NS P p ℓ)
  have pA3 := pcount_fA (SchnorrID.kFin P) (SchnorrID.kFin P + 1) (SchnorrID.lAns P ℓ) (NS P p ℓ)
  have pC1 := pcount_fC true
  have pC0 := pcount_fC false
  have p4' := pcount_p4 (NS P p ℓ)
  have pPo := pcount_post0 P.width (SS P) (NS P p ℓ)
  have pR := pcount_rest0 (FS p) (NS P p ℓ) (pwS P ℓ)
  have pN := pcount_nop42 (2 : Fin 42)
  have qA1 : pcount (fA 1 0 (SchnorrID.lAns P ℓ) (NS P p ℓ)) ≤ 300 * Y := by omega
  have qA2 : pcount (fA (P.width + 1) (P.width + 1) (SchnorrID.lAns P ℓ) (NS P p ℓ)) ≤ 300 * Y := by
    omega
  have qA3 : pcount (fA (SchnorrID.kFin P) (SchnorrID.kFin P + 1) (SchnorrID.lAns P ℓ)
      (NS P p ℓ)) ≤ 300 * Y := by omega
  have qC1 : pcount (fC true) ≤ 300 * Y := by omega
  have qC0 : pcount (fC false) ≤ 300 * Y := by omega
  have q4 : pcount (p4 (NS P p ℓ)) ≤ 300 * Y := by omega
  have qPo : pcount (post0 P.width (SS P) (NS P p ℓ)) ≤ 300 * Y := by omega
  have qR : pcount (rest0 (FS p) (NS P p ℓ) (pwS P ℓ)) ≤ 400 * Y := by omega
  have qN : pcount (Prog.nop (2 : Fin 42)) ≤ 300 * Y := by omega
  have hBf : BS P p ℓ t ≤ 150 * Y := hB
  -- clocks of the loop-free programs: `≤ 300 (2·150 + 2·300 + 5) Y² = 271500 Y²`
  have tA1 := tbB (lf_fA 1 0 (SchnorrID.lAns P ℓ) (NS P p ℓ)) hY1 qA1 hBf
  have tA2 := tbB (lf_fA (P.width + 1) (P.width + 1) (SchnorrID.lAns P ℓ) (NS P p ℓ)) hY1 qA2 hBf
  have tA3 := tbB (lf_fA (SchnorrID.kFin P) (SchnorrID.kFin P + 1) (SchnorrID.lAns P ℓ)
    (NS P p ℓ)) hY1 qA3 hBf
  have tC1 := tbB (lf_fC true) hY1 qC1 hBf
  have tC0 := tbB (lf_fC false) hY1 qC0 hBf
  have t4 := tbB (lf_p4 (NS P p ℓ)) hY1 q4 hBf
  have tPo := tbB (lf_post0 P.width (SS P) (NS P p ℓ)) hY1 qPo hBf
  have tN := tbB lf_nop2 hY1 qN hBf
  -- the coin-drawing program
  have tPre := tbT_pre0 ℓ (FS p) (NS P p ℓ) (pwS P ℓ) (BS P p ℓ t)
  have e1 : (ℓ + 1) * (2 * (BS P p ℓ t + (ℓ + 1)) + 5) ≤ 2 * 309 * Y ^ 2 :=
    mul_le_sq (by omega) (by omega)
  have e2 : (BS P p ℓ t + (ℓ + 1) + 1) ^ 2 ≤ 153 * 153 * Y ^ 2 := by
    rw [sq]; exact mul_le_sq (by omega) (by omega)
  have e3 : pcount (rest0 (FS p) (NS P p ℓ) (pwS P ℓ)) *
      (2 * (2 * (BS P p ℓ t + (ℓ + 1)) + pcount (rest0 (FS p) (NS P p ℓ) (pwS P ℓ))) + 5) ≤
      400 * 1417 * Y ^ 2 := mul_le_sq qR (by omega)
  have hmT := machTime_le Mc
  have hmT' : machTime Mc ≤ 30 * Y ^ 2 := hmT.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcY 2))
  -- the clock bound
  have hQ : QS P p ℓ t + 2 * SchnorrID.lAns P ℓ + 42 ≤ PQS * Y ^ 2 := by
    have l1 : SchnorrID.lAns P ℓ ≤ 10 * Y ^ 2 := lin_le_sq hY1 (by omega)
    have l2 : SchnorrID.nIn P p ≤ 10 * Y ^ 2 := lin_le_sq hY1 (by omega)
    have l3 : SchnorrID.kFin P ≤ 4 * Y ^ 2 := lin_le_sq hY1 (by omega)
    have l4 : P.width ≤ 1 * Y ^ 2 := lin_le_sq hY1 (by omega)
    have l5 : 1 ≤ Y ^ 2 := Nat.one_le_pow _ _ hY1
    simp only [QS, zTime, fTime, iTime, takeTime, queryTime, PQS, ← hMc]
    omega
  -- the numbers of states
  have sA1 := sizeP (lf_fA 1 0 (SchnorrID.lAns P ℓ) (NS P p ℓ)) qA1
  have sA2 := sizeP (lf_fA (P.width + 1) (P.width + 1) (SchnorrID.lAns P ℓ) (NS P p ℓ)) qA2
  have sA3 := sizeP (lf_fA (SchnorrID.kFin P) (SchnorrID.kFin P + 1) (SchnorrID.lAns P ℓ)
    (NS P p ℓ)) qA3
  have sC1 := sizeP (lf_fC true) qC1
  have sC0 := sizeP (lf_fC false) qC0
  have s4 := sizeP (lf_p4 (NS P p ℓ)) q4
  have sPo := sizeP (lf_post0 P.width (SS P) (NS P p ℓ)) qPo
  have sN := sizeP lf_nop2 qN
  have sPre := size_pre0 ℓ (FS p) (NS P p ℓ) (pwS P ℓ)
  have hms := machStates_le Mc
  have hms' : machStates Mc ≤ 20 * Y ^ 2 := hms.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcY 2))
  have c0 := card_zR Mc ℓ (FS p) (NS P p ℓ) (pwS P ℓ) P.width (SS P) (BS P p ℓ t)
  have c1 := card_fR Mc 0 0 1 0 (SchnorrID.lAns P ℓ) (NS P p ℓ) (BS P p ℓ t) true
  have c2 := card_fR Mc 1 P.width (P.width + 1) (P.width + 1) (SchnorrID.lAns P ℓ) (NS P p ℓ)
    (BS P p ℓ t) false
  have c3 := card_fR Mc 2 (SchnorrID.kFin P) (SchnorrID.kFin P) (SchnorrID.kFin P + 1)
    (SchnorrID.lAns P ℓ) (NS P p ℓ) (BS P p ℓ t) false
  have c4 := card_iR Mc (SchnorrID.nIn P p) (NS P p ℓ) (BS P p ℓ t)
  have hZ : 1 + ∑ o, (9 + (Fintype.card (HfS P p ℓ t o).State + 1)) ≤ PZS * Y ^ 2 := by
    rw [Fin.sum_univ_five]
    have k0 : Fintype.card (HfS P p ℓ t 0).State = Fintype.card (zR Mc ℓ (FS p) (NS P p ℓ)
      (pwS P ℓ) P.width (SS P) (BS P p ℓ t)).State := rfl
    have k1 : Fintype.card (HfS P p ℓ t 1).State = Fintype.card (fR Mc 0 0 1 0
      (SchnorrID.lAns P ℓ) (NS P p ℓ) (BS P p ℓ t) true).State := rfl
    have k2 : Fintype.card (HfS P p ℓ t 2).State = Fintype.card (fR Mc 1 P.width (P.width + 1)
      (P.width + 1) (SchnorrID.lAns P ℓ) (NS P p ℓ) (BS P p ℓ t) false).State := rfl
    have k3 : Fintype.card (HfS P p ℓ t 3).State = Fintype.card (fR Mc 2 (SchnorrID.kFin P)
      (SchnorrID.kFin P) (SchnorrID.kFin P + 1) (SchnorrID.lAns P ℓ) (NS P p ℓ) (BS P p ℓ t)
      false).State := rfl
    have k4 : Fintype.card (HfS P p ℓ t 4).State = Fintype.card (iR Mc (SchnorrID.nIn P p)
      (NS P p ℓ) (BS P p ℓ t)).State := rfl
    rw [k0, k1, k2, k3, k4]
    have l2 : SchnorrID.nIn P p ≤ 10 * Y ^ 2 := lin_le_sq hY1 (by omega)
    have l3 : SchnorrID.kFin P ≤ 4 * Y ^ 2 := lin_le_sq hY1 (by omega)
    have l4 : P.width ≤ 1 * Y ^ 2 := lin_le_sq hY1 (by omega)
    have l5 : 1 ≤ Y ^ 2 := Nat.one_le_pow _ _ hY1
    have l6 : ℓ ≤ 1 * Y ^ 2 := lin_le_sq hY1 (by omega)
    have l7 : Y ≤ Y ^ 2 := hY2
    simp only [PZS]
    omega
  have hm : 42 + mTapes Mc = 45 + 2 * Mc.tapes := by simp [mTapes]; ring
  have := factor_le5 (HfS P p ℓ t) (QS P p ℓ t) (SchnorrID.lAns P ℓ) Mc.tapes Y PZS PQS hm hY1
    h3k hkY hZ hQ
  exact this

end Factor

/-! ### The routines exist -/

/-- **`Foundations.SchnorrID.simRoutines_exist`**, proved: the five routines `HfS` with the
transcript law `trS`, clock bound `QS`, factor at most `KS (costC + 1)^6 X^24`. -/
theorem simRoutines_exist_proof :
    ∃ Kr er : ℕ, ∀ (P : DLog.ZpParams) (p : ID.Params) (ℓ t : ℕ), P.Valid → 2 ^ ℓ ≤ P.q →
      ∃ (m : ℕ) (Hf : Fin 5 → Relay.FwdRoutine (m + 3) 3) (Q : ℕ)
        (tr : List Bool → PMF (List Bool)),
        (∀ o, (Hf o).time ≤ Q) ∧
        InlineFwd.fwdFactor0 Hf Q (SchnorrID.lAns P ℓ) 1 * InlineFwd.wsFactor 1 ≤
          Kr * (P.width + ℓ + t + p.secBits + 1) ^ er ∧
        (∀ x, ∀ w ∈ (tr x).support, w.length ≤ SchnorrID.lAns P ℓ) ∧
        (∀ α, α < P.q →
          tr (encodeTuple [ID.paramsWord p, SchnorrID.vkOf P α]) = SchnorrID.simTr P ℓ t α) ∧
        ∀ (τ : Type) (O' : Fin 3 × List Bool → StateT τ PMF (List Bool)) (o : Fin 5)
          (b : List Bool) (s : SchnorrID.SimSt), s.2.length ≤ SchnorrID.nIn P p + 1 →
          Relay.FwdRuns O' (Hf o) (Inline.layout b [] (SchnorrID.encSt s))
            (fun u => (SchnorrID.ojS P p ℓ tr O' (o, b) (s, u)).map
              fun r => (Inline.layout b r.1 (SchnorrID.encSt r.2.1), r.2.2)) := by
  refine ⟨KS * (SchnorrM.SchnorrImpl.costC + 1) ^ 6, 24, fun P p ℓ t hv _ => ?_⟩
  refine ⟨42 + mTapes (McS P ℓ t), HfS P p ℓ t, QS P p ℓ t, trS P p ℓ t, hQ_S P p ℓ t, ?_,
    trS_le, fun α _ => trS_eq hv α, fun τ O' o b s hs => hruns_S O' b o s hs⟩
  have h1 := factor_S (p := p) (ℓ := ℓ) (t := t) hv
  have h2 := McS_cost_le (p := p) (ℓ := ℓ) (t := t) hv
  set X := P.width + ℓ + t + p.secBits + 1 with hX
  have hX1 : 1 ≤ X := by omega
  have hX4 : X ≤ X ^ 4 := by
    calc X = X ^ 1 := (pow_one X).symm
      _ ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
  have hY : (McS P ℓ t).cost + X ≤ (SchnorrM.SchnorrImpl.costC + 1) * X ^ 4 := by
    rw [add_mul, one_mul]; omega
  calc InlineFwd.fwdFactor0 (HfS P p ℓ t) (QS P p ℓ t) (SchnorrID.lAns P ℓ) 1 *
        InlineFwd.wsFactor 1
      ≤ KS * ((McS P ℓ t).cost + X) ^ 6 := h1
    _ ≤ KS * ((SchnorrM.SchnorrImpl.costC + 1) * X ^ 4) ^ 6 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hY 6)
    _ = KS * (SchnorrM.SchnorrImpl.costC + 1) ^ 6 * X ^ 24 := by
        rw [mul_pow, ← pow_mul, mul_assoc]

end Foundations.SchnorrIDR
