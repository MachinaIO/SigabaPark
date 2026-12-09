import Definitions.Def_Foundations_AKEOnlineClassifier

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck AKEOnlinePublicIssuer
open AKEOnlineClassifier

theorem Foundations.AKE.online_ttp_serialized_completion (rows : List W) (sid : ℕ) (w : W) (phase : Waiting) (c : Claim)
    (ready : ((AKEPublicClassifier.scan [] (encodeTuple rows)).foldl next {}).waiting.lookup sid=some phase)
    (decoded : candidate phase w=some c) :
    classify (encodeTuple (rows++[encodeTuple [unary 2,unary sid,w,[],unary 2]]))=
      (close ((AKEPublicClassifier.scan [] (encodeTuple rows)).foldl next {}) sid c).result := by
  sorry
