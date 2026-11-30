import Definitions.Def_Foundations_IDRepeatedCoupling

open SigabaNeo Foundations Foundations.IDRepeatedHost Cslib

/-- State-preserving embedding of a marked verifier into the native oracle experiment. -/
theorem Foundations.IDRepeatedHost.native_coupling {r : ℕ} (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (vk sk : W)
    (A : Machine 4) (input : W) :
    A.runWith (embedded j p I vk sk) input (mark j (initial r))=
      (A.runWith (host p I vk sk) input (initial r)).map (fun a => (a.1,mark j a.2)) := by
  sorry
