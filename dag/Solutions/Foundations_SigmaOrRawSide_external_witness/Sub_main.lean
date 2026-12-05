import Definitions.Def_Foundations_SigmaOrRawSide

open Classical
open Foundations
open SigabaNeo Cslib Probability SigmaProtocol SigmaNativeFinalResume SigmaOrClosedABI SigmaActiveVerdict
open Foundations.SigmaOrRawSide

/-- The input is an independent public challenge. Only the other branch's key pair is sampled locally. The output is the payload of the native OR extractor; validity is tested by the one-way challenger after the inverter returns. -/
theorem solution (R : Relation) (p : Params) (J : Impl sig) (ss : SpecialSound (relation R R) p J)
    (A : Machine 5) (check : R.Y × R.Y → Check p.chalLen) (keys : PMF (R.X × R.Y)) (probe : Probe R A)
    (valid : ∀ y t c z,check y t c z=true → Accepting (R:=relation R R) p J y t (List.ofFn c) z)
    (shared : ∀ b,SigmaOrActive.coins keys probe b=SigmaOrActive.coins keys probe false) :
    let ε := (SigmaActiveRawFork.once A check (SigmaOrActive.coins keys probe false) true).toReal
    (ε^2-ε/2^p.chalLen)/2 ≤ (game R p J A check keys probe true).toReal := by
  exact Foundations.SigmaOrRawSide.lower R p J ss A check keys probe valid shared
