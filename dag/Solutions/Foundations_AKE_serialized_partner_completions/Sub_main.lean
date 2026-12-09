import Definitions.Def_Foundations_AKEPublicClassifier

open Foundations
open SigabaNeo SigabaNeo.Tape.Prog Cslib AKEPartner AKEOneFlows AKEOnePartner AKEOneSessions Turing.MultiTapeTM
open AKEPublicClassifier

theorem solution (rows : List W) (i j : ℕ) (f : First) (r : Reply)
    (right : j∈(view (encodeTuple rows)).right) (left : i∉(view (encodeTuple rows)).right)
    (ready : (view (encodeTuple rows)).first.lookup i=some f) :
    let firstFinish := encodeTuple [unary 2,unary j,firstWord f,replyWord r,unary 2]
    let secondFinish := encodeTuple [unary 2,unary i,replyWord r,[],unary 2]
    classify (encodeTuple (rows++[firstFinish]))=responder (view (encodeTuple rows)).corrupt f ∧
      classify (encodeTuple (rows++[firstFinish,secondFinish]))=connected j := by
  exact AKEPublicClassifier.consecutive rows i j f r right left ready
