import Definitions.Def_Foundations_CDHMasked_Games

open Foundations.CDHMasked

theorem solution {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
    (e : ZMod q ≃ₗ[ZMod q] G) (A : Two q G) :
    twoGame e A true ≤ cdh e (second e A) true := two_bound e A
