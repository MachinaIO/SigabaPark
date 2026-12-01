import Definitions.Def_Foundations_IDReplayBank

open SigabaNeo Cslib Foundations Foundations.IDNamedFork Foundations.IDNativeReplay

/-- Native machine replay with the entire chronological commitment log. -/
theorem Foundations.IDReplayBank.serialized_bank {r h : ℕ} (A : Machine 1) (N : ℕ) (x b : W) (v : Fin r → C h)
    (len : (IDPairLoader.outer b x).length≤N) :
    ((IDReplayNative.machine A N).runWith bank (IDPairLoader.outer b x) (List.ofFn v,[])).map
      (fun a => (a.1,a.2.2))=PMF.pure (evaluate A x b v) := by
  sorry
