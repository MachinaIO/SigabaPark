import Definitions.Def_Foundations_CDHMasked_Games

open Foundations.CDHMasked

theorem solution {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    (e : ZMod q ≃ₗ[ZMod q] G) (A : One q G) :
    oneGame e A true ≤ cdh e (first e A) true := one_bound e A
