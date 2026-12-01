import Definitions.Def_Foundations_FSMixedDecrypt

open Foundations
open SigabaNeo Cslib ROM SigmaProtocol DLog FSCCAReplayRecords
open FSElGamalResponse
open Foundations.FSMixedDecrypt

theorem solution  (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (coins secret : ℕ) (cap : 2^p.chalLen≤P.q)
    (h : ROM.Params) (u : Schnorr.Stmt P) (key : (u.val : ZMod P.p)=Schnorr.gen P^secret)
    (rs : List Record) (xs : List Word) (s : ROM.State)
    (good : ∀ x∈xs,∀ ct,parse P x=some ct → ∀ c,checks P ((Schnorr.rel P).encY ct.v) ct.t c ct.z=true →
      (ct.v.val : ZMod P.p)≠1 → verified P p coins u rs ct c) :
    FSMixedDecrypt.run P h u (FSMixedDecrypt.recover P p coins u rs) xs s=FSMixedDecrypt.run P h u (fun ct _ => PMF.pure (plain P secret ct)) xs s := by
  apply FSMixedDecrypt.batch <;> assumption
