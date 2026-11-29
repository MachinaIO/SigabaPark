import Definitions.Def_Foundations_Impl_Schnorr
import Theorems.Thm_Foundations_Schnorr_machines_exist

open SigabaNeo Foundations

theorem solution :
    ∃ C d : ℕ, ∀ (P : DLog.ZpParams) (p : SigmaProtocol.Params) (t : ℕ) (R : Registry), P.Valid →
      2 ^ p.chalLen ≤ P.q → P.q * 2 ^ p.secBits ≤ 2 ^ t →
      ∃ u : Submission (SigmaProtocolStat (Schnorr.rel P) p) R,
        (∀ i, u.deps i = []) ∧
        u.N ≤ C * (P.width + t + p.secBits + p.chalLen + 1) ^ d ∧
        Spec (SigmaProtocolStat (Schnorr.rel P) p) R u := by
  obtain ⟨C, d, hm⟩ := Foundations.Schnorr.machines_exist
  refine ⟨C, d, fun P p t R hv hcq hst => ?_⟩
  obtain ⟨impl, hl, hc⟩ := hm P p t hv hcq
  exact ⟨Schnorr.submission P p R impl _, fun _ => rfl, le_rfl,
    Schnorr.spec_of_laws P p R impl t _ hv hcq hst hl hc⟩
