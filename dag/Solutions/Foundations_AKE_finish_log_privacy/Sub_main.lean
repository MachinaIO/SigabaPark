import Definitions.Def_Foundations_AKEOneSessions

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOnePartner
open AKEOneSessions

theorem solution (s : State) (i : ℕ) (st : Instance) (msg out pid k pid' k' : W) :
    (finish s i st msg out pid k).2=(finish s i st msg out pid' k').2 ∧
    (finish s i st msg out pid k).1.output=(finish s i st msg out pid' k').1.output := by
  exact AKEOneSessions.finish_log s i st msg out pid k pid' k'
