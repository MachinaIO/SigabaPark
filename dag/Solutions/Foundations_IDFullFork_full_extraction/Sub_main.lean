import Definitions.Def_Foundations_IDFullFork

open SigabaNeo Cslib Foundations Cslib.Probability Foundations.SigmaProtocol Foundations.IDFullFork
open Foundations.IDNamedFork (W extractPass)

/-- The full native four-channel experiment satisfies the tight repeated-verifier extraction bound for fixed keys. -/
theorem solution {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound R p J) (y : R.Y)
    (d : ID.Params) (I : Impl ID.sig) (vk sk : W) (keep : W → W)
    (laws : IDDirectBridge.Laws d I p.chalLen vk keep (Accepting p J y)) (A : Machine 4) (x : W) :
    let ε := (game r d I vk sk A x true).toReal
    ε^2/r-ε/2^p.chalLen≤((Forking.fork (seeds A (IDTranscript.transcript d I vk sk)) (play (r:=r) R p J y A x keep)).bind
      (extractPass R p J) true).toReal := by
  exact IDFullFork.security R p J ss y d I vk sk keep laws A x
