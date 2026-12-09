import Definitions.Def_Foundations_OAEPRightExposure
namespace Foundations.OAEPRightExposure
open SigabaNeo Cslib Cslib.Probability ROM OAEPJournalInterpreter OAEPChallengeReadHit
open scoped ENNReal
theorem _root_.solution {α : Type} (plus : Bool) (p : Params) (h z Q : ℕ) (cap : h≤p.outLen)
    (st : ROM.State) (next : Word → Script α) (targets : Word → Set Word)
    (attempts : Word → Word → α × ROM.State → Finset Word)
    (cover : ∀ r t v y,hit (targets r) y.2 → r∈attempts t v y)
    (budget : ∀ t v y,y∈(run p st (next (blocks plus h z t v))).support → (attempts t v y).card≤Q) :
    OAEPRetainedChallenge.risk plus p h z st next targets ≤
      (∑' v,uniformWord z v * ∑' t,uniformWord h t * ∑' raw,uniformWord p.outLen raw *
        (run p (install st (right plus v) raw) (next (blocks plus h z t v))).toOuterMeasure
          {y | seed h t raw∈attempts t v y ∧ hit {right plus v} y.2}) + Q*(1/2^h:ℝ≥0∞) := by
  exact OAEPRightExposure.challenge plus p h z Q cap st next targets attempts cover budget
end Foundations.OAEPRightExposure
