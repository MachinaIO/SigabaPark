import Definitions.Def_Foundations_MultiKeyFixedIndex

open Foundations SigabaNeo Cslib Foundations.NonceSealTape Foundations.MultiKeyAdaptiveTape Foundations.MultiKeyFixedIndex

theorem Foundations.MultiKeyFixedIndex.adaptive_law {σ : Type} (p : Cipher.Params) (I : Impl Cipher.sig) (R j : ℕ) (A : Machine 1)
    (O : Fin 1 × W → StateT σ PMF W) (x : W) (u : σ) :
    (machine p I R j A).runWith O x u =
      (A.runWith (joint p I R O) x (MultiKeyScheduleTape.instructions j 0 A.time,u)).map
        (fun z => (z.1,z.2.2)) := by
  sorry
