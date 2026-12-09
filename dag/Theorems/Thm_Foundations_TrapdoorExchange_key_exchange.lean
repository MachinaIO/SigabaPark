import Definitions.Def_Foundations_TrapdoorExchange

open Foundations Foundations.TrapdoorExchange SigabaNeo

theorem Foundations.TrapdoorExchange.key_exchange (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig)
    (hc : TDF.Correct p I) (how : TDF.OneWay p I)
    (hs : (2:ℝ)^q.secBits * factor p q I ≤ 2^p.secBits) :
    KeyExchange.cost (impl p q I) ≤ implementationBound p q I ∧
    prob (KeyExchange.execute q (impl p q I)) (fun e => e.kA=e.kB) = 1 ∧
    KeyExchange.EavesdropSecure q (impl p q I) := by
  sorry
