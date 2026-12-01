import Definitions.Def_Foundations_AKEExperiment

open Foundations
open SigabaNeo Cslib AKEPartner
open AKEExperiment

theorem solution {S : Type} (d : Driver S) (pf : Partner) (K : PMF W) (m : Mode)
    (ideal : Bool) (q : Fin 7 × W) (s : S) (rs : List Record) :
    (deliver d pf K m ideal q (s,rs)).map (fun x => x.2.1)=(d.step q s).map Prod.snd := by
  exact AKEExperiment.observation d pf K m ideal q s rs
