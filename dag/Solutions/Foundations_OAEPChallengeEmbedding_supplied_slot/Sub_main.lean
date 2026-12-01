import Definitions.Def_Foundations_OAEPChallengeEmbedding

namespace Foundations.OAEPChallengeEmbedding
open SigabaNeo Cslib ROM OAEPGuardedGame


theorem _root_.solution {S : Type} (D : Trapdoor) (pk sk : Word)
    (key : (pk,sk)∈(TDF.keyGen D.t D.impl).support)
    (accept : Fin 3 × Word → S → Bool) (save : Word → S → S)
    (other : Fin 3 × Word → S → PMF (Word × S)) (A : Machine 3) (input : Word) (j : ℕ) (s : S) :
    let μ := (OAEPImageSampler.machine D).run (OAEPImageSampler.packet pk)
    ((A.runWith (localPort μ accept save other) input (.wait j,s)).bind
      fun z => (draw μ z.2).map (z.1,·)) =
      ((TDF.samp D.t D.impl pk).bind (TDF.eval D.t D.impl pk)).bind fun target =>
        A.runWith (suppliedPort μ accept save other) input (some j,target,s) := by
  exact embedding D pk sk key accept save other A input j s

end Foundations.OAEPChallengeEmbedding
