import Definitions.Def_Foundations_AKECAPortMark

open Foundations
open SigabaNeo Cslib AKEPartner AKEOneFlows AKECAOracle AKECertificateStop
open AKECAPortMark

theorem solution (g : Config) (pk sk : W) (q : Fin 7 × W) (b : Base) (log : Journal) :
    ProbOracleComp.runWith (AKENativeCA.ports g pk sk) (mark g q b) log=PMF.pure (detect g pk q b,log) := by
  exact AKECAPortMark.law g pk sk q b log
