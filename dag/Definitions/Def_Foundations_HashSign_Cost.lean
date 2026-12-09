import Definitions.Def_Foundations_HashSign_Machines

/-!
# Hash-and-sign machines: the cost

The machines `G'`, `S'`, `V'` of `Def_Foundations_HashSign_Machines` are five-stage chains: three
tape-program stages of cost at most `KM · X^4` each (`ElG.machCost`: their primitive counts and
input bounds are at most `10000 X`) and two sub-machine calls of cost at most `15923000 · X²`
(`ElG.onFirstCost`), so each costs at most `KE · X^16` (`ElG.chainCost`), with
`X = Nb + Signature.cost s + CRHash.cost hI ≤ (Pp + 3) · (Signature.cost s + CRHash.cost hI)`
(`X_le`; `Pp` depends only on `λ`, `pS`, `pH`). Hence
`Signature.cost impl ≤ costK · (Signature.cost s + CRHash.cost hI)^16` (`cost_le`), which proves
the theorem node `Foundations.HashSign.impl_exists_poly` (`impl_exists_poly`). The degree `16`
comes from the multiplicative cost bound of `Machine.andThenLin` over five stages, as for
encrypt-then-MAC and ElGamal; the constants are not optimized.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.HashSignM

open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM Foundations.ElGamalM.ElG
open NumberKit SchnorrM SchnorrM.SchnorrImpl DHM

section CostSec

variable (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) (s : Impl Signature.sig)
  (hI : Impl CRHash.sig)

/-- The size parameter: the glue bound and the costs of `S` and `H`. -/
def X : ℕ := Nb secBits pS pH s hI + Signature.cost s + CRHash.cost hI

/-- The part of the glue bound fixed by the parameters. -/
def Pp : ℕ := 2 * ((pwP secBits pH).length + (pwS pS).length + (pwH pH).length +
    (encFinset pH.msgLens).length) + 10

variable {secBits pS pH s hI}

theorem cost_pos : 1 ≤ Signature.cost s + CRHash.cost hI := by
  have := (s.machine Signature.Alg.keyGen).one_le_cost
  unfold Signature.cost; unfold Machine.cost at this; omega

theorem Nb_le_X : Nb secBits pS pH s hI ≤ X secBits pS pH s hI := by unfold X; omega

theorem one_le_X : 1 ≤ X secBits pS pH s hI := by
  have := cost_pos (s := s) (hI := hI); unfold X; omega

theorem X_le : X secBits pS pH s hI ≤ (Pp secBits pS pH + 3) * (Signature.cost s + CRHash.cost hI) := by
  have hc := cost_pos (s := s) (hI := hI)
  have hS : (s.machine Signature.Alg.keyGen).time + (s.machine Signature.Alg.sign).time +
      (s.machine Signature.Alg.verify).time ≤ Signature.cost s := by
    unfold Signature.cost; omega
  have hH : (hI.machine CRHash.Alg.setup).time + (hI.machine CRHash.Alg.hash).time ≤
      CRHash.cost hI := by
    unfold CRHash.cost; omega
  have h1 : X secBits pS pH s hI ≤ Pp secBits pS pH + 3 * (Signature.cost s + CRHash.cost hI) := by
    simp only [X, Nb, Pp]; omega
  nlinarith

/-- The tape-program stages. -/
theorem stageCost {setup post : Prog 42} {A B : ℕ} (h : Shape 0 setup coreT post A B)
    (hA : A ≤ 10000 * X secBits pS pH s hI) (hB : B ≤ 10000 * X secBits pS pH s hI) :
    (machB 0 setup coreT post (nn secBits pS pH s hI)).cost ≤ KM * X secBits pS pH s hI ^ 4 := by
  have hX1 := one_le_X (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hNb := Nb_le_X (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  exact machCost h size_coreT _ _ hX1 hA hB (by simp only [nn]; omega)

/-- The sub-machine calls. -/
theorem cost_sub {M : Machine} (h : M.cost ≤ Signature.cost s + CRHash.cost hI) :
    (Carry.onFirst M (nn secBits pS pH s hI)).cost ≤ 15923000 * X secBits pS pH s hI ^ 2 := by
  have hX1 := one_le_X (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hNb := Nb_le_X (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  exact onFirstCost _ _ _ hX1 (h.trans (by unfold X; omega)) (by simp only [nn]; omega)

theorem cost_signM : (signM secBits pS pH s hI).cost ≤ KE * X secBits pS pH s hI ^ 16 := by
  have hNb := Nb_le_X (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hX1 := one_le_X (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hN10 : 10 ≤ Nb secBits pS pH s hI := by simp only [Nb]; omega
  have hw1 := len_pwH_le (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hw2 := len_pwS_le (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hH : (hI.machine CRHash.Alg.hash).cost ≤ Signature.cost s + CRHash.cost hI := by
    unfold CRHash.cost Machine.cost; omega
  have hS : (s.machine Signature.Alg.sign).cost ≤ Signature.cost s + CRHash.cost hI := by
    unfold Signature.cost Machine.cost; omega
  refine chainCost _ _ _ _ _ _ (stageCost (shapeA _ _ _) ?_ ?_) (cost_sub hH)
    (stageCost (EtMM.shapeKE _ _ _) ?_ ?_) (cost_sub hS) (stageCost (shapeZ _) ?_ ?_)
  · simp only [setupA, pcount, pcount_rdN]; omega
  · simp only [postA, pcount, DHM.pcount_emitW, pcount_frmN, nn, Prog.length_frame]; omega
  · simp only [EtMM.setupKE, setupZ, pcount, pcount_rdN, pcount_dec1P]; omega
  · simp only [EtMM.postKE, pcount, DHM.pcount_emitW, pcount_frmN, nn, Prog.length_frame]; omega
  · simp only [setupZ, pcount, pcount_rdN, pcount_dec1P]; omega
  · simp only [postZ, pcount, pcount_frmN]; omega

theorem cost_verM : (verM secBits pS pH s hI).cost ≤ KE * X secBits pS pH s hI ^ 16 := by
  have hNb := Nb_le_X (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hX1 := one_le_X (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hN10 : 10 ≤ Nb secBits pS pH s hI := by simp only [Nb]; omega
  have hw1 := len_pwH_le (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hw2 := len_pwS_le (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hcap : 2 * HashSign.sigCap s + 2 ≤ Nb secBits pS pH s hI := by
    rw [HashSign.sigCap]; simp only [Nb]; omega
  have hH : (hI.machine CRHash.Alg.hash).cost ≤ Signature.cost s + CRHash.cost hI := by
    unfold CRHash.cost Machine.cost; omega
  have hV : (s.machine Signature.Alg.verify).cost ≤ Signature.cost s + CRHash.cost hI := by
    unfold Signature.cost Machine.cost; omega
  refine chainCost _ _ _ _ _ _ (stageCost (shapeAV _ _ _ _) ?_ ?_) (cost_sub hH)
    (stageCost (shapeKV _ _ _) ?_ ?_) (cost_sub hV) (stageCost (shapeZV _) ?_ ?_)
  · simp only [setupAV, setupA, pcount, pcount_rdN, EtMM.pcount_dropN', Prog.nop]; omega
  · simp only [postAV, postA, pcount, DHM.pcount_emitW, pcount_frmN, nn, Prog.length_frame]
    omega
  · simp only [setupKV, setupZ, pcount, pcount_rdN, pcount_dec1P]; omega
  · simp only [postKV, pcount, DHM.pcount_emitW, pcount_frmN, nn, Prog.length_frame]; omega
  · simp only [setupZV, setupZ, pcount, pcount_rdN, pcount_dec1P]; omega
  · simp only [postZV, pcount, pcount_frmN, Prog.nop]; omega

theorem cost_genM : (genM secBits pS pH s hI).cost ≤ KE * X secBits pS pH s hI ^ 16 := by
  have hNb := Nb_le_X (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hX1 := one_le_X (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hN10 : 10 ≤ Nb secBits pS pH s hI := by simp only [Nb]; omega
  have hw1 := len_pwH_le (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hw2 := len_pwS_le (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hP : (hI.machine CRHash.Alg.setup).cost ≤ Signature.cost s + CRHash.cost hI := by
    unfold CRHash.cost Machine.cost; omega
  have hG : (s.machine Signature.Alg.keyGen).cost ≤ Signature.cost s + CRHash.cost hI := by
    unfold Signature.cost Machine.cost; omega
  refine chainCost _ _ _ _ _ _ (stageCost (shapeAG _) ?_ ?_) (cost_sub hP)
    (stageCost (shapeKG _ _) ?_ ?_) (cost_sub hG) (stageCost (shapeZG _ _) ?_ ?_)
  · simp only [pcount, Prog.nop]; omega
  · simp only [postAG, DHM.pcount_emitW, List.length_append, Prog.length_frame]; omega
  · simp only [setupZ, pcount, pcount_rdN, pcount_dec1P]; omega
  · simp only [postKG, pcount, pcount_moveN, pcount_frmN, nn]; omega
  · simp only [setupZG, pcount, pcount_rdN, EtMM.pcount_pairP, Prog.nop]; omega
  · simp only [postZG, pcount, pcount_frmN, nn]; omega

/-- The constant of the cost bound. -/
def costK (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) : ℕ :=
  3 * KE * (Pp secBits pS pH + 3) ^ 16

/-- **The cost of the implementation** is at most `costK · (cost s + cost hI)^16`. -/
theorem cost_le :
    Signature.cost (impl secBits pS pH s hI) ≤
      costK secBits pS pH * (Signature.cost s + CRHash.cost hI) ^ 16 := by
  have cG := cost_genM (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have cS := cost_signM (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have cV := cost_verM (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hXl := X_le (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  have hX16 : X secBits pS pH s hI ^ 16 ≤
      (Pp secBits pS pH + 3) ^ 16 * (Signature.cost s + CRHash.cost hI) ^ 16 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hXl 16
  have hsum : Signature.cost (impl secBits pS pH s hI) =
      (genM secBits pS pH s hI).cost + (signM secBits pS pH s hI).cost +
        (verM secBits pS pH s hI).cost := by
    unfold Signature.cost Machine.cost
    rw [machine_keyGen, machine_sign, machine_verify]
    ring
  rw [hsum, costK]
  calc (genM secBits pS pH s hI).cost + (signM secBits pS pH s hI).cost +
        (verM secBits pS pH s hI).cost
      ≤ KE * X secBits pS pH s hI ^ 16 + KE * X secBits pS pH s hI ^ 16 +
          KE * X secBits pS pH s hI ^ 16 := by omega
    _ = 3 * KE * X secBits pS pH s hI ^ 16 := by ring
    _ ≤ 3 * KE * ((Pp secBits pS pH + 3) ^ 16 * (Signature.cost s + CRHash.cost hI) ^ 16) :=
        Nat.mul_le_mul_left _ hX16
    _ = 3 * KE * (Pp secBits pS pH + 3) ^ 16 * (Signature.cost s + CRHash.cost hI) ^ 16 := by
        ring

end CostSec

/-- **Hash-and-sign machines exist** with polynomial cost (`Foundations.HashSign.impl_exists_poly`,
with the degree `16`). -/
theorem impl_exists_poly (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) :
    ∃ K d : ℕ, ∀ (s : Impl Signature.sig) (hI : Impl CRHash.sig), ∃ impl : Impl Signature.sig,
      HashSign.IsHashSignImpl secBits pS pH s hI impl ∧
        Signature.cost impl ≤ K * (Signature.cost s + CRHash.cost hI) ^ d :=
  ⟨costK secBits pS pH, 16, fun s hI => ⟨impl secBits pS pH s hI, isHashSignImpl, cost_le⟩⟩

end Foundations.HashSignM
