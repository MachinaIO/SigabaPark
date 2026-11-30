import Definitions.Def_Foundations_CDHMaskedCost

open Cslib Foundations Foundations.CDHMasked 

theorem Foundations.CDHMasked.second_straight_line {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] (e : ZMod q ≃ₗ[ZMod q] G) (A : Two q G) (s t : G) :
    twoCode.ops+1 ≤ 15 ∧ second e A s t =
      (uniformS q).bind fun μ => (A (μ • e 1) t s).map fun z =>
        twoCode.eval ![z.1,z.2.1,μ] ![t,z.2.2.2.1,z.2.2.2.2,z.2.2.1,(0:G)] := by sorry
