import Definitions.Def_Foundations_Impl_DH
import Theorems.Thm_Foundations_DH_machines_exist

open SigabaNeo Foundations

theorem solution :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : KeyExchange.Params) (t k : ℕ), P.Valid → 1 ≤ p.corrBits →
      (2 : ℝ) ^ p.secBits * ((1 + (P.q : ℝ) / 2 ^ t) ^ 2 * DH.reformatFactor P p) ≤ 2 ^ k →
      ∃ u : Submission (AnonKeyExchange p) DH.cdhRegistry,
        u.deps (0 : Fin 2) = [] ∧ u.deps (1 : Fin 2) = [DH.cdhPremise P k] ∧
        u.N ≤ C * (P.width + t + p.secBits + p.corrBits + 1) ^ d ∧
        Spec (AnonKeyExchange p) DH.cdhRegistry u := by
  obtain ⟨C, d, hm⟩ := Foundations.DH.machines_exist
  refine ⟨C, d, fun P p t k hv hκ hpar => ?_⟩
  obtain ⟨impl, st, hl, hc⟩ := hm P p t hv
  have hq : 1 ≤ P.q := hv.2.1.one_lt.le
  exact ⟨DH.submission p P impl _ k, rfl, rfl, le_rfl,
    DH.spec_of_laws p P impl st t _ k hq hκ hl hc hpar⟩
