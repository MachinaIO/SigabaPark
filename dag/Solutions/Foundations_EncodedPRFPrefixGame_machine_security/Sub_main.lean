import Definitions.Def_Foundations_EncodedPRFPrefixSecurity

open Foundations Foundations.EncodedPRFPrefixGame Foundations.EncodedPRFForward Foundations.PrefixFreePRF SigabaNeo SigabaNeo.Tape

theorem solution (p : Params) (b : W → Blocks) (I : Impl PRF.sig)
    (hf : WellFormed p I) (hs : PrefixFreeSecure p I)
    (valid : ∀ w, b w ≠ [] → IsInput p (b w))
    (pf : ∀ w v, b w ≠ [] → b v ≠ [] → ¬ ProperPrefix (b w) (b v))
    (inj : ∀ q v, b q ≠ [] → b q = b v → q = v)
    (P : Prog 6) (A : Machine 1) (B : ℕ) (hl : P.LoopFree) (hc : P.CoinFree)
    (he : clean P (encodeTuple ∘ b) A.time)
    (hb : ∀ q : W, q.length ≤ A.time → (encodeTuple (b q)).length ≤ B) :
    IndistBits p.secBits (factor P A.time B p.outLen*A.cost)
      (outputsOne (realGame p b I A)) (outputsOne (idealGame p b A)) := by
  exact security p b I hf hs valid pf inj P A B hl hc he hb
