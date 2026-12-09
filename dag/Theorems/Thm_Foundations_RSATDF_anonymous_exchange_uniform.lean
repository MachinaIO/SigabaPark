import Definitions.Def_Foundations_TDFExchange_Security
import Definitions.Def_Foundations_TDFExchange_Cost
import Definitions.Def_Foundations_Impl_RSA

open SigabaNeo Foundations

theorem Foundations.RSATDF.anonymous_exchange_uniform  : ∃ C d : ℕ, ∀ (p : TDF.Params) (q : KeyExchange.Params) (rp : RSA.Params) (T k : ℕ)
    (h : (RSA.primePairs rp.primeBits rp.e).Nonempty), RSA.Admissible rp → 1 ≤ q.corrBits →
    let L := (TDF.paramsWord p).length + (KeyExchange.paramsWord q).length +
      C * (rp.primeBits + T + p.secBits + rp.e.size + 1)^d + 2
    (2:ℝ)^p.secBits * (RSATDF.reformatFactor p rp + 2^k * RSATDF.rsaFail rp T) ≤ 2^k →
    (2:ℝ)^q.secBits * (TDFExchange.redK * L^4 : ℕ) ≤ 2^p.secBits →
    ∃ u : Submission (AnonKeyExchange q) RSATDF.rsaRegistry,
      u.deps (0 : Fin 2) = [] ∧ u.deps (1 : Fin 2) = [RSATDF.rsaPremise rp k] ∧
      u.N ≤ TDFExchange.honestK * L^20 ∧ Spec (AnonKeyExchange q) RSATDF.rsaRegistry u := by sorry
