import Definitions.Def_Foundations_OAEPWitnessSlot
namespace Foundations.OAEPWitnessSlot
open SigabaNeo Cslib ROM OAEPGuardedGame
theorem _root_.solution {S : Type} (D : Trapdoor) (accept : Fin 3 × Word → S → Bool) (save : Word → S → S)
    (other : Word → Fin 3 × Word → S → PMF (Word × S)) (A : Machine 3)
    (input : Word → Word) (j : ℕ) (s : S) :
    ((TDF.keyGen D.t D.impl).bind fun k =>
      (A.runWith (localPort (pairs D k.1) accept save (other k.1)) (input k.1) (.inl j,s)).bind
        fun z => (draw (pairs D k.1) z.2).map (z.1,·)) =
    (TDF.draw D.t D.impl).bind fun t =>
      (A.runWith (OAEPChallengeEmbedding.suppliedPort ((OAEPImageSampler.machine D).run (OAEPImageSampler.packet t.pk))
        accept save (other t.pk)) (input t.pk) (some j,t.y,s)).map fun z => (z.1,tag t.x z.2) := by
  exact OAEPWitnessSlot.embedding D accept save other A input j s
end Foundations.OAEPWitnessSlot
