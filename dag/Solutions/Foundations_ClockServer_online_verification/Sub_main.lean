import Definitions.Def_Foundations_ClockServer

open Foundations SigabaNeo

theorem solution (w : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (c t : ℕ) (k v : List Bool) (past : List (ℕ × List Bool))
    (wf : PRF.WellFormed p I) (hk : k.length=p.keyLen) (hv : v.length=p.outLen) (d : ShamirQuotient.K w=p.inLen)
    (clock : t<2^w) (period : 30<2^w) (nowrap : ClockOTP.slot t+c<2^p.inLen) (ordered : ClockCache.Ordered 0 past (ClockOTP.slot t)) :
    (ClockServer.verifier w p I c (4*c+1)).cost ≤ ClockServer.bound w p I c (4*c+1) ∧
    let F := CounterOnline.value p I k
    let h := ClockCache.run F c [] past
    let result := ClockOTP.check F t c h v
    (ClockServer.verifier w p I c (4*c+1)).run (Turing.MultiTapeTM.frame (SigabaNeo.Lattices.Algo.toBits w t ++ k) ++ (v ++ CacheTransition.records p.inLen h)) =
      PMF.pure (result.1 :: CacheTransition.records p.inLen result.2) := by
  exact ⟨ClockServer.cost ..,ClockServer.reachable w p I c t k v past wf hk hv d clock period nowrap ordered⟩
