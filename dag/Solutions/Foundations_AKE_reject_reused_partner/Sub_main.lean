import Definitions.Def_Foundations_AKEPartner

open Foundations
open SigabaNeo Cslib
open AKEPartner

theorem solution (K : PMF W) (m : Mode) (e : Exposure) (log : List Record)
    (i : Finish) (now j : ℕ) (r : Record) (hr : r∈log) (hc : r.cls=connected j) :
    effective K m e log i now (connected j)=PMF.pure none := by
  exact AKEPartner.second_connection K m e log i now j r hr hc
