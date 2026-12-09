import Definitions.Def_Foundations_AKEOnlineClassifier

open Foundations
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck AKEOnlinePublicIssuer
open AKEOnlineClassifier

theorem solution (v : View) (i k j : ℕ) (a b : Claim)
    (op : b.right=(!a.right)) (users : b.user=a.peer) (peers : b.peer=a.user)
    (ac : a.peer∉v.corrupt) (bc : b.peer∉v.corrupt)
    (ai : v.issued.entries.lookup a.key=some j) (bi : v.issued.entries.lookup b.key=some j)
    (first : v.available.lookup (j,!a.right,a.peer,a.user)=none) :
    (close v i a).result=fresh ∧ (close (close v i a) k b).result=connected i := by
  exact AKEOnlineClassifier.paired v i k j a b op users peers ac bc ai bi first
