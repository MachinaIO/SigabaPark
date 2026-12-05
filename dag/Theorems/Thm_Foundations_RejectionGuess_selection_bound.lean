import Definitions.Def_Foundations_RejectionGuessBound

open SigabaNeo Cslib Foundations Foundations.RejectionGuess

theorem Foundations.RejectionGuess.selection_bound (p : Cipher.Params) (impl : Impl AE.sig)
    (one b : Bool) (A : Machine 2) (Qd : ℕ)
    (hQ : OracleComp.IsCostBounded charge (A.machine.runOracle A.time (Cipher.paramsWord p)) Qd) :
    prob (AuthenticatedRejection.game p impl one b true A) (fun r => r.2.2 = true) ≤
      ∑ j ∈ Finset.range Qd, ciProbability p impl one b A j := by
  sorry
