import Definitions.Def_Foundations_IDKeyFork

open SigabaNeo Cslib Foundations Cslib.Probability Foundations.SigmaProtocol Foundations.IDKeyFork
open Foundations.IDNamedFork (W extractPass)

/-- The complete four-channel identification experiment over generated keys satisfies the tight repeated-verifier extraction bound. -/
theorem solution {r : ℕ} (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound R p J)
    (d : ID.Params) (I : Impl ID.sig) (y : W → R.Y) (keep : W → W → W)
    (laws : ∀ k∈(ID.gen d I).support,IDDirectBridge.Laws d I p.chalLen k.1 (keep k.1) (Accepting p J (y k.1)))
    (A : Machine 4) :
    let ε := (((IDRepeatedHost.real r d I A).map (fun a => (IDRepeatedHost.winner a.2.2).isSome)) true).toReal
    ε^2/r-ε/2^p.chalLen≤((Forking.fork (seeds d I A) (play (r:=r) R p J d y A keep)).bind
      (extractPass R p J) true).toReal := by
  exact IDKeyFork.security R p J ss d I y keep laws A
