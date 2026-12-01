import Definitions.Def_Foundations_RSAFDHIntervalKeys

open Foundations SigabaNeo Cslib ROM RSATDF RSATDF.MachCommon RSAFDHIntervalKeys

/-- The probability of an adaptive native forgery is at most its average under the RSA assumption key law plus the two bounded prime-generation failure probabilities. -/
theorem solution (c : Gen.Cfg) (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ) (ha : RSA.Admissible rp)
    (spec : c.Spec rp.primeBits (dWidth rp)) (ok : fb∈RSA.primePairs rp.primeBits rp.e)
    (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (installed : i.machine Signature.Alg.keyGen=machine c rp T fb) (lim : Option ℕ) (A : Machine 2) :
    prob (ROMSignature.forgeExp h p i lim A) (Signature.Wins p) ≤
      prob ((RSA.modLaw rp ⟨fb,ok⟩).bind (game h p i lim A ∘ keyPair c rp)) (Signature.Wins p)
        + 2*(primeRate rp)^T := by
  exact RSAFDHIntervalKeys.transfer c rp T fb ha spec ok h p i installed lim A
