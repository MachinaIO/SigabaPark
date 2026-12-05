import Definitions.Def_Foundations_CDHMasked_Games

open Foundations.CDHMasked

theorem Foundations.CDHMasked.one_reduction {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    (e : ZMod q ≃ₗ[ZMod q] G) (A : One q G) :
    oneGame e A true ≤ cdh e (first e A) true := by sorry
