import Definitions.Def_Foundations_OkamotoSessionRawFork

namespace Foundations.OkamotoSessionRawComparison
open SigabaNeo Cslib Cslib.Probability DLog OkamotoSingleActive OkamotoAdaptiveFork
open OkamotoSessionFork (F Challenge)
open SigmaNativeFinalResume
open scoped ENNReal
def privateInput (P : ZpParams) (p : SigmaProtocol.Params) (w y : F P × F P) :=
  OkamotoSessionReply.pre P p (P.elt y.1.val) (P.elt y.2.val) w.1 w.2
noncomputable def real (P : ZpParams) (p : SigmaProtocol.Params) (A : Machine 5) (t N T cap : ℕ) : Probe P (Option (Saved A)) :=
  fun w y => OkamotoSessionRawFork.probe A (OkamotoSessionFork.input P y)
    (OkamotoSessionRawFork.raw P p t N T cap (encodeTuple [P.elt y.1.val,privateInput P p w y]))
noncomputable def ideal (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (p : SigmaProtocol.Params) (A : Machine 5)
    (t N T cap : ℕ) : Probe P (Option (Saved A)) :=
  fun w y => OkamotoSessionRawFork.probe A (OkamotoSessionFork.input P y)
    (OkamotoSessionRawFork.ideal P v y.1 p t N T cap (privateInput P p w y))
theorem compare (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (p : SigmaProtocol.Params) (A : Machine 5)
    (t N T cap : ℕ) (hq : 2^p.chalLen≤P.q)
    (fits : ∀ w y,(encodeTuple [P.elt y.1.val,privateInput P p w y]).length≤cap) :
    let f := real P p A t N T cap
    let g := ideal P v p A t N T cap
    let att := SigmaSingleActive.final A (OkamotoSessionFork.codec P v p) (OkamotoSessionFork.check P v p)
    let ι := OkamotoSessionFork.embed P p hq
    |(attempt P ι att f true).toReal-(attempt P ι att g true).toReal|≤loss t A.time P.q ∧
      |(OkamotoActive.game ι (1:F P) att f true).toReal-(OkamotoActive.game ι (1:F P) att g true).toReal|≤loss t A.time P.q := by
  intro f g att ι
  have eq : ENNReal.ofReal (loss t A.time P.q)=A.time*(OkamotoAdaptiveNonce.error P.q t+OkamotoAdaptiveNonce.error P.q t) := by
    rw [loss,show 2*((2^t%P.q:ℕ):ℝ)/(2^t:ℕ)=
      (((2^t%P.q:ℕ):ℝ)/(2^t:ℕ))+(((2^t%P.q:ℕ):ℝ)/(2^t:ℕ)) by ring]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_natCast];rfl
  have close (w y) : CloseTo (f w y) (g w y) (ENNReal.ofReal (loss t A.time P.q)) := by
    rw [eq]
    exact OkamotoSessionRawFork.capture P v y.1 p A t N T cap _ _ (fits w y)
  have pos : 0≤loss t A.time P.q := by unfold loss;positivity
  exact ⟨event pos (attempts P ι att close),event pos (forks P ι att close)⟩
end Foundations.OkamotoSessionRawComparison
