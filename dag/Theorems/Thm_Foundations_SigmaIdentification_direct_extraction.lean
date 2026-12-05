import Definitions.Def_Foundations_SigmaIdentification

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.SigmaProtocol Foundations.SigmaCompose Foundations.SigmaIdentification
variable {C X Y T Z : Type} [Fintype C] [Nonempty C] (P : Protocol C X Y T Z) (keys : PMF (X × Y))

/-- Theorem 19.14. The explicit two-run extractor wins the one-way key game with probability at least epsilon squared minus epsilon over the challenge-space size. -/
theorem Foundations.SigmaIdentification.direct_extraction [∀ x y, Decidable (P.rel x y)] (h : P.Sound) (A : Impersonator Y T C Z) :
    (Game.succProbability ((asSigma P).directAttack keys A) : ℝ)^2 -
      Game.succProbability ((asSigma P).directAttack keys A) / Fintype.card C ≤
      Game.succProbability (oneWayGame keys P.rel (A.rewind P.extract)) := by
  sorry
