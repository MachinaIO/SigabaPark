import Definitions.Def_Foundations_GrayParallelMAC

open Foundations SigabaNeo Cslib Foundations.EncodedPRF Foundations.PrefixCBCExpansion Foundations.GrayParallelMAC

theorem Foundations.GrayParallelMAC.adaptive_evaluation {n T w : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K) (hn : 0<n)
    (hw : w≤n) (a : Tree (Relay.WordLe T) (Block w)) (g : Block n → Block n) :
    let t := transcript g (test e X hn hw a)
    let u := transcript (fun q => TruncatedCBC.first hw (tag e X hn g q.val)) a
    t.1=u.1 ∧ t.2.length≤1+(T/n+1)*u.2.length := by
  sorry
