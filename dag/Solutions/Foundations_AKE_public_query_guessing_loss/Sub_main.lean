import Definitions.Def_Foundations_AKEPublicROQuery

open Foundations
open SigabaNeo Cslib Cslib.Probability.PMF AKEPartner AKEROMInputs
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
open AKEPublicROQuery

theorem solution {α β : Type} (Q : ℕ) (D : PMF α) (journal : α → ROM.State)
    (key : α → W) (recover : W → Option β) (target : α → β)
    (solves : ∀ z, recover (key z)=some (target z)) :
    (D.map (event (fun z => key z∈((journal z).publicLog.take (Q+1))))) true ≤
      ((Q+1 : ℕ) : ENNReal)*(((uniformOfFintype (Fin (Q+1))).bind fun j =>
        D.map (event (fun z => ((journal z).publicLog[j.val]?).bind recover=some (target z)))) true) := by
  exact AKEPublicROQuery.loss Q D journal key recover target solves
