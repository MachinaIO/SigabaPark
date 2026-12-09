import Definitions.Def_Foundations_TrapdoorExchange

open Foundations Foundations.TrapdoorExchange SigabaNeo

theorem solution (p : TDF.Params) (q : KeyExchange.Params) (I : Impl TDF.sig)
    (hc : TDF.Correct p I) (how : TDF.OneWay p I)
    (hs : (2:ℝ)^q.secBits * factor p q I ≤ 2^p.secBits) :
    KeyExchange.cost (impl p q I) ≤ implementationBound p q I ∧
    prob (KeyExchange.execute q (impl p q I)) (fun e => e.kA=e.kB) = 1 ∧
    KeyExchange.EavesdropSecure q (impl p q I) := by
  refine ⟨implementation_cost .., agree p q I hc, ?_⟩
  intro A
  have he : KeyExchange.advantage q (impl p q I) A = TDF.owAdv p I (reduce p q I A) :=
    by unfold KeyExchange.advantage TDF.owAdv TDF.powAdv; rw [equal_game p q I hc A]
  exact NumberKit.winBits_of_reduction (c := 1) (δ := 0) (by norm_num) (by norm_num)
    A.one_le_cost (by simpa using he.le) (reduction_cost p q I A)
    (how (reduce p q I A)) (by simpa using hs)
