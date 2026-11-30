import Definitions.Def_Foundations_CipherLeak

open Foundations SigabaNeo SigabaNeo.Tape CipherLeak Cslib.Crypto.Protocols.PerfectSecrecy

theorem Foundations.CipherLeak.length_test (n : ℕ) (hn : 0 < n) :
    ¬ (variableLengthOTP n).PerfectlySecret ∧
    (emptyTest n).cost = emptyClock n +
      6 * (emptyP.size + 4) * 3^3 * 3^0 * Machine.entryBits 3 (emptyP.size + 4) 0 ∧
    ∀ (m c : {w : List Bool // w.length ≤ n}),
      c ∈ ((variableLengthOTP n).ciphertextDist m).support →
      (emptyTest n).run c.val = PMF.pure [decide (m.val = [])] := by
  sorry
