import Definitions.Def_Foundations_RSAExchange

open SigabaNeo Foundations Foundations.RSATDF

theorem Foundations.RSAExchange.key_exchange :
    ∃ C d : ℕ, ∀ (tp : TDF.Params) (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ),
    fb ∈ RSA.primePairs rp.primeBits rp.e → RSA.Admissible rp →
    ∃ I : Impl TDF.sig, TDF.Correct tp I ∧
      (TDF.draw tp I).map obs = idealTriples rp T fb ∧
      TDF.cost I ≤ C * (rp.primeBits + T + tp.secBits + rp.e.size + 1)^d ∧
      ∀ q : KeyExchange.Params,
      KeyExchange.cost (TrapdoorExchange.impl tp q I) ≤ TrapdoorExchange.implementationBound tp q I ∧
      prob (KeyExchange.execute q (TrapdoorExchange.impl tp q I)) (fun e => e.kA=e.kB) = 1 ∧
      ∀ k : ℕ, RSAAssumption.HardAt rp k →
      (2 : ℝ)^tp.secBits * (reformatFactor tp rp + 2^k * rsaFail rp T) ≤ 2^k →
      (2 : ℝ)^q.secBits * TrapdoorExchange.factor tp q I ≤ 2^tp.secBits →
      KeyExchange.EavesdropSecure q (TrapdoorExchange.impl tp q I) := by
  sorry
