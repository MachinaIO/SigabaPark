import Definitions.Def_Foundations_HashSign_HHMach

/-!
# Hash-and-sign (Theorem 13.1): the cost of the closed handler machine of `B_H`

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). The closed handler machine `handM`
(`Def_Foundations_HashSign_HHMach`) is a five-stage chain: three 42-tape glue stages of cost at most
`KM · Y^4` (`ElG.machCost`: their primitive counts and the frame bound are at most `10000 Y`) and
two sub-machine calls of cost at most `15923000 · Y²` (`ElG.onFirstCost`), so
`cost handM ≤ KE · Y^16` (`ElG.chainCost`) with `Y = (N + 1)(W + cost s + cost hI)`
(`W = Nb + EH N + 2`, the word bound). As `Nb + cost s + cost hI ≤ (Pp + 3)(cost s + cost hI)`
and `EH N ≤ cE · (cost s + cost hI)(N + 1)`, `Y ≤ handK0 · Z²` with `Z = (cost s + cost hI)(N + 1)`
(`Y_le`), hence `cost handM ≤ handK · Z^32` (`cost_handM_le`).

Main result: `handlerSpec : HandlerSpec secBits pS pH (handK secBits pS pH) 32`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignHH

open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.HashSignLoops Foundations.HashSignM
  Foundations.HashSignH

variable {secBits : ℕ} {pS : Signature.Params} {pH : CRHash.Params} {s : Impl Signature.sig}
  {hI : Impl CRHash.sig}

theorem sum_map_le (ls : List ℕ) :
    (ls.map fun l => l + 8).sum ≤ 8 * (ls.map fun l => 2 * l + 1).sum := by
  induction ls with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; omega

theorem pcount_lenTest_le (y z g m : Fin 42) :
    pcount (lenTest y z g m (lsH pH)) ≤ 8 * (encFinset pH.msgLens).length + 1 := by
  rw [pcount_lenTest]
  have h1 : (encFinset pH.msgLens).length = ((lsH pH).map fun l => 2 * l + 1).sum := by
    rw [encFinset, GGM.length_encodeTuple', List.map_map, lsH]
    congr 1
    apply List.map_congr_left
    intro l _
    simp [unary]
  have := sum_map_le (lsH pH)
  omega

/-- The size parameter. -/
def YH (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) (s : Impl Signature.sig)
    (hI : Impl CRHash.sig) (N : ℕ) : ℕ :=
  (N + 1) * (WH secBits pS pH s hI N + Signature.cost s + CRHash.cost hI)

theorem W_le_Y (N : ℕ) : WH secBits pS pH s hI N + Signature.cost s + CRHash.cost hI ≤
    YH secBits pS pH s hI N := by
  unfold YH; nlinarith

theorem NW_le_Y (N : ℕ) : N * WH secBits pS pH s hI N ≤ YH secBits pS pH s hI N := by
  unfold YH; nlinarith

theorem one_le_YH (N : ℕ) : 1 ≤ YH secBits pS pH s hI N := by
  have := W_le_Y (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI) N
  have : 1 ≤ WH secBits pS pH s hI N := by unfold WH; omega
  omega

/-- **The cost of the closed handler machine** in the size parameter. -/
theorem cost_handM_Y (N : ℕ) :
    (handM secBits pS pH s hI N).cost ≤ KE * YH secBits pS pH s hI N ^ 16 := by
  have hY1 := one_le_YH (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI) N
  have hWY := W_le_Y (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI) N
  have hNW := NW_le_Y (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI) N
  have hNb := Nb_def (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  set W := WH secBits pS pH s hI N with hW
  set F := FH secBits pS pH s hI N with hF
  set Y := YH secBits pS pH s hI N with hYd
  have hWd : W = Nb secBits pS pH s hI + EH pH s hI N + 2 := rfl
  have hFd : F = 16 * W := rfl
  have hH : (hI.machine CRHash.Alg.hash).cost ≤ Y := by
    have : (hI.machine CRHash.Alg.hash).cost ≤ CRHash.cost hI := by
      unfold CRHash.cost Machine.cost; omega
    omega
  have hS : (s.machine Signature.Alg.sign).cost ≤ Y := by
    have : (s.machine Signature.Alg.sign).cost ≤ Signature.cost s := by
      unfold Signature.cost Machine.cost; omega
    omega
  unfold handM machAH machKH machZH
  rw [← hW, ← hF]
  clear_value Y F W
  refine chainCost _ _ _ _ _ _
    (machCost (shapeA _ _ _ _ _ _) size_coreT _ _ hY1 ?_ ?_ (by omega))
    (onFirstCost _ _ _ hY1 hH (by omega))
    (machCost (shapeKH _ _ _) size_coreT _ _ hY1 ?_ ?_ (by omega))
    (onFirstCost _ _ _ hY1 hS (by omega))
    (machCost (shapeZH _ _) size_coreT _ _ hY1 ?_ ?_ (by omega))
  · simp only [pA1, pA2, pcount, pcount_rdN, pcount_unyN, pcount_cntN, DHM.pcount_emitW,
      List.length_replicate, Prog.nop]
    have hls := pcount_lenTest_le (pH := pH) (12 : Fin 42) 13 14 15
    generalize pcount (lenTest (12 : Fin 42) 13 14 15 (lsH pH)) = q at hls ⊢
    have e : N * (8 * W + 6) = 8 * (N * W) + 6 * N := by ring
    have : N ≤ Y := by
      have : N ≤ N * W := Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega
  · simp only [pA3, pcount, pcount_frmN, DHM.pcount_emitW, Prog.length_frame, Prog.nop,
      List.length_cons, List.length_nil]
    generalize (pwH pH).length = a1 at *
    generalize (pwP secBits pH).length = a2 at *
    generalize (pwS pS).length = a3 at *
    generalize (encFinset pH.msgLens).length = a4 at *
    omega
  · simp only [EtMM.setupKE, setupZ, pcount, pcount_rdN, pcount_dec1P]; omega
  · simp only [postKH, EtMM.postKE, pcount, DHM.pcount_emitW, pcount_frmN, pcount_moveN,
      Prog.length_frame]
    generalize (pwH pH).length = a1 at *
    generalize (pwP secBits pH).length = a2 at *
    generalize (pwS pS).length = a3 at *
    generalize (encFinset pH.msgLens).length = a4 at *
    omega
  · simp only [setupZH, setupZ, pcount, pcount_rdN, pcount_dec1P]; omega
  · simp only [postZH, pcount, pcount_frmN, Prog.nop]; omega

/-- The constant of the bound on the size parameter. -/
def handK0 (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) : ℕ :=
  Pp secBits pS pH + cE pH + 6

theorem Y_le (N : ℕ) :
    YH secBits pS pH s hI N ≤
      handK0 secBits pS pH * ((Signature.cost s + CRHash.cost hI) * (N + 1)) ^ 2 := by
  have hc := cost_pos' s hI
  have hX := X_le (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hE := EH_le pH s hI N
  unfold HashSignM.X at hX
  unfold YH WH handK0
  rw [add_assoc (Nb secBits pS pH s hI + EH pH s hI N + 2)]
  generalize Signature.cost s + CRHash.cost hI = c at *
  generalize Nb secBits pS pH s hI = nb at *
  generalize EH pH s hI N = e at *
  generalize Pp secBits pS pH = p at *
  generalize cE pH = q at *
  have h1 : nb + e + 2 + c ≤ (p + q + 6) * (c * (N + 1)) := by
    have : c ≤ c * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have : (p + 3) * c ≤ (p + 3) * (c * (N + 1)) := Nat.mul_le_mul_left _ this
    nlinarith
  have h2 : N + 1 ≤ c * (N + 1) := Nat.le_mul_of_pos_left _ hc
  generalize c * (N + 1) = z at *
  calc (N + 1) * (nb + e + 2 + c) ≤ z * ((p + q + 6) * z) := Nat.mul_le_mul h2 (by omega)
    _ = (p + q + 6) * z ^ 2 := by ring

/-- The constant of the cost bound. -/
def handK (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) : ℕ :=
  KE * handK0 secBits pS pH ^ 16

/-- **The cost of the closed handler machine.** -/
theorem cost_handM_le (N : ℕ) :
    (handM secBits pS pH s hI N).cost ≤
      handK secBits pS pH * ((Signature.cost s + CRHash.cost hI) * (N + 1)) ^ 32 := by
  have h1 := cost_handM_Y (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI) N
  have h2 := Y_le (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI) N
  have h3 := Nat.pow_le_pow_left h2 16
  generalize (Signature.cost s + CRHash.cost hI) * (N + 1) = z at *
  calc (handM secBits pS pH s hI N).cost ≤ KE * YH secBits pS pH s hI N ^ 16 := h1
    _ ≤ KE * (handK0 secBits pS pH * z ^ 2) ^ 16 := Nat.mul_le_mul_left _ h3
    _ = handK secBits pS pH * z ^ 32 := by
        unfold handK; rw [mul_pow, ← pow_mul]; ring

/-- **The closed handler machines** (`HandlerSpec`). -/
theorem handlerSpec (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) :
    HandlerSpec secBits pS pH (handK secBits pS pH) 32 :=
  fun s hI N => ⟨handM secBits pS pH s hI N, fun C st hC hs => run_handM N C st hC hs,
    cost_handM_le N⟩

end Foundations.HashSignHH
