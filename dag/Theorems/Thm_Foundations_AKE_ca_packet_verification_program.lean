import Definitions.Def_Foundations_AKEWireCheck

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKEIncomingCertificates
open AKEPublicClassifier AKECertificateStop
open AKEWireCheck

theorem Foundations.AKE.ca_packet_verification_program (g : Config) (pk : W) (q : Fin 7 × W) (b : Base) :
    (mark g pk q b).eval=PMF.pure (detect g pk q b) := by
  sorry
