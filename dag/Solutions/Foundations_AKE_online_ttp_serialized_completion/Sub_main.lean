import Definitions.Def_Foundations_AKEOnlineClassifier

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck AKEOnlinePublicIssuer
open AKEOnlineClassifier

theorem solution (rows : List W) (sid : ℕ) (w : W) (phase : Waiting) (c : Claim)
    (ready : ((AKEPublicClassifier.scan [] (encodeTuple rows)).foldl next {}).waiting.lookup sid=some phase)
    (decoded : candidate phase w=some c) :
    classify (encodeTuple (rows++[encodeTuple [unary 2,unary sid,w,[],unary 2]]))=
      (close ((AKEPublicClassifier.scan [] (encodeTuple rows)).foldl next {}) sid c).result := by
  exact AKEOnlineClassifier.completion rows sid w phase c ready decoded
