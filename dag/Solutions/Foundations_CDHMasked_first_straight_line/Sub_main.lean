import Definitions.Def_Foundations_CDHMaskedCost

open Cslib Foundations Foundations.CDHMasked 

theorem solution {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] (e : ZMod q ≃ₗ[ZMod q] G) (A : One q G) (s t : G) :
    oneCode.ops+2 ≤ 15 ∧ first e A s t =
      (uniformS q).bind fun μ => (uniformS q).bind fun ν =>
        (A (μ • e 1) (ν • e 1) s t).map fun z =>
          oneCode.eval ![z.1,μ,ν] ![z.2,s,t,e 1,(0:G)] := first_costed e A s t
