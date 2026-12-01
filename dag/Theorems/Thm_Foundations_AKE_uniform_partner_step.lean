import Definitions.Def_Foundations_AKEUniformPartner

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment
open AKEUniformPartner

theorem Foundations.AKE.uniform_partner_step {S : Type} (d : Driver S) (F : Family) (K : PMF W) (m : Mode) (ideal : Bool)
    (q : Fin 7 × W) (st : S × List Record) (T : ℕ)
    (budget : ∀ r∈(d.step q st.1).support, (d.publicLog r.2).length≤T) :
    deliver d (F.code T) K m ideal q st=operation d F K m ideal q st := by
  sorry
