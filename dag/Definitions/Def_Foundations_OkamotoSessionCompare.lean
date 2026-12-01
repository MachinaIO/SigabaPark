import Definitions.Def_Foundations_OkamotoSessionFork

namespace Foundations.OkamotoSessionFork
open SigabaNeo Cslib DLog OkamotoSingleActive OkamotoAdaptiveFork
noncomputable def embed (P : ZpParams) [Fact P.q.Prime] (p : SigmaProtocol.Params) (bound : 2^p.chalLen≤P.q) :
    Challenge p ↪ F P where
  toFun c := LinearSigma.challenge P.q (List.ofFn c)
  inj' := by
    intro c d eq
    have small (c : Challenge p) : Schnorr.cval (List.ofFn c)<P.q :=
      (Schnorr.cval_lt _).trans_le (by simpa using bound)
    have val := congrArg ZMod.val eq
    simp only [LinearSigma.challenge,ZMod.val_natCast_of_lt (small c),ZMod.val_natCast_of_lt (small d)] at val
    exact List.ofFn_injective (Schnorr.cval_inj _ _ (by simp) val)
theorem security (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (p : SigmaProtocol.Params)
    (bound : 2^p.chalLen≤P.q) (M : Machine 5) (t k : ℕ) :
    let ι := embed P p bound
    let A := SigmaSingleActive.final M (codec P v p) (check P v p)
    let probe := realProbe P v p (algorithms P p t) M (input P)
    let ε := (attempt P ι A probe true).toReal
    let δ := loss t M.time P.q
    (ε^2-ε/2^p.chalLen-2*δ)*(1-1/(P.q:ℝ))≤
      (OkamotoSingleSampled.sampledGame P v ι A probe k true).toReal+δ+loss k 1 P.q := by
  have H := OkamotoSingleSampled.security P v (embed P p bound) p (algorithms P p t) M
    (input P) (codec P v p) (check P v p) t k (fun h => Okamoto.laws P p t v h bound)
  simpa only [Challenge,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] using H
end Foundations.OkamotoSessionFork
