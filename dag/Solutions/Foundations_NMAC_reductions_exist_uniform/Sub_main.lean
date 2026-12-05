import Definitions.Def_Foundations_NMAC_Uniform

import Definitions.Def_Foundations_NMAC_TwoQueries
import Definitions.Def_Foundations_Cascade_Cost

open SigabaNeo Foundations

theorem solution : ¬ (
    ∃ c e : ℕ, ∀ (kappa n ell secBits secBits' : ℕ) (fpad : List Bool)
      (f : Impl PRF.sig) (F' : List Bool → List Bool → List Bool),
      kappa + fpad.length = n → 1 ≤ n →
      NMAC.Computes (NMAC.prfP secBits kappa n) f F' →
      PRF.WellFormed (NMAC.prfP secBits kappa n) f →
      ∀ A : Machine 1, ∃ B₁ B₂ : Machine 1,
        NMAC.Red1Law secBits kappa n ell secBits' fpad F' A B₁ ∧
        NMAC.Red2Law secBits kappa n ell secBits' (Nat.log 2 A.time + 1) A B₂ ∧
        B₁.cost ≤ c * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f * A.cost) ^ e ∧
        B₂.cost ≤ c * ((secBits + secBits' + kappa + n + ell + 1) * PRF.cost f * A.cost) ^ e) := by
  rintro ⟨c,e,H⟩
  have dz (M : Machine) (h : M.Deterministic) : (StreamCipher.zeroMachine M).Deterministic := h
  let m := StreamCipher.zeroMachine (Cascade.Tape.loadM [] 0)
  have hd : m.Deterministic := dz _ (Cascade.Tape.det_loadM [] 0)
  let f := Cascade.Tape.wrap m hd
  have hc : NMAC.Computes (NMAC.prfP 0 0 1) f (fun _ _ => []) := by
    intro k x _ _
    change PRF.evalWith _ _ _ _ = _
    rw [Cascade.Tape.wrap_eval,StreamCipher.run_zeroMachine,PMF.pure_map]
    simp [StreamCipher.dec1,StreamCipher.decodeTuple_one_nil]
  have hw : PRF.WellFormed (NMAC.prfP 0 0 1) f := by
    intro k x hk hx y hy
    rw [hc k x hk hx,PMF.mem_support_pure_iff] at hy
    subst y
    rfl
  obtain ⟨_,B,_,hB,_⟩ := H 0 1 1 0 0 [false] f _ rfl (by decide) hc hw NMAC.PairPrefix.twoQ
  exact NMAC.PairPrefix.no_red2 B hB
