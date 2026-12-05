import Definitions.Def_Foundations_AKEOnlinePublicIssuer

/-! # OnlineTTP partner classification from serialized public traffic
The classifier recovers the enrollment status, the nonce pair, the peer and
ticket, and the public issuance index. For honest peers, the first completion
for an issuance is fresh; a compatible later completion can consume its
session index. Both delivery orders use the same rule.
-/
namespace Foundations.AKEOnlineClassifier
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck AKEOnlinePublicIssuer

inductive Waiting where
  | left (user rP : W)
  | right (peer user rP rQ : W)

structure Claim where
  right : Bool
  user : W
  peer : W
  key : W

def candidate (phase : Waiting) (w : W) : Option Claim := do
  match phase with
  | .left user rP =>
    let some [c,t,peer,rQ] := fields 4 w | none
    return ⟨false,user,peer,lookupKey user peer rP rQ ⟨c,t⟩⟩
  | .right peer user rP rQ =>
    let some [c,t] := fields 2 w | none
    return ⟨true,user,peer,lookupKey user peer rP rQ ⟨c,t⟩⟩

structure View where
  issued : Ledger := {}
  corrupt : List W := []
  waiting : List (ℕ × Waiting) := []
  available : List ((ℕ × Bool × W × W) × ℕ) := []
  result : AKEPartner.Class := vulnerable

def close (v : View) (sid : ℕ) (c : Claim) : View :=
  if c.peer∈v.corrupt then {v with result:=vulnerable} else
  match v.issued.entries.lookup c.key with
  | none => {v with result:=vulnerable}
  | some j =>
    let opposite := (j,!c.right,c.peer,c.user)
    match v.available.lookup opposite with
    | some i => {v with result:=connected i,available:=v.available.filter (fun e => e.1 != opposite)}
    | none => {v with result:=fresh,available:=((j,c.right,c.user,c.peer),sid)::v.available}

def next (v : View) (row : W) : View := Id.run do
  match AKEPublicClassifier.scan [] row with
  | [[],id] => return {v with corrupt:=id::v.corrupt}
  | [[true,true,true],_,_] => return {v with issued:=observe v.issued row}
  | [[true,true],idx,w,out,status] =>
    if status=[] then
      if let some [rP,rQ,peer,user] := fields 4 out then
        return {v with waiting:=(idx.length,.right peer user rP rQ)::v.waiting}
      if let some [rP,user] := fields 2 out then
        return {v with waiting:=(idx.length,.left user rP)::v.waiting}
    if status=[true,true] then
      if let some c := (v.waiting.lookup idx.length).bind (fun wait => candidate wait w) then return close v idx.length c
      return {v with result:=vulnerable}
    return v
  | _ => return v

def classify (wire : W) : AKEPartner.Class := ((AKEPublicClassifier.scan [] wire).foldl next {}).result

theorem completion (rows : List W) (sid : ℕ) (w : W) (phase : Waiting) (c : Claim)
    (ready : ((AKEPublicClassifier.scan [] (encodeTuple rows)).foldl next {}).waiting.lookup sid=some phase)
    (decoded : candidate phase w=some c) :
    classify (encodeTuple (rows++[encodeTuple [unary 2,unary sid,w,[],unary 2]]))=
      (close ((AKEPublicClassifier.scan [] (encodeTuple rows)).foldl next {}) sid c).result := by
  simp only [AKEPublicClassifier.parse] at ready ⊢
  simp [classify,AKEPublicClassifier.parse,List.foldl_append,next,unary,ready,decoded]

theorem paired (v : View) (i k j : ℕ) (a b : Claim)
    (op : b.right=(!a.right)) (users : b.user=a.peer) (peers : b.peer=a.user)
    (ac : a.peer∉v.corrupt) (bc : b.peer∉v.corrupt)
    (ai : v.issued.entries.lookup a.key=some j) (bi : v.issued.entries.lookup b.key=some j)
    (first : v.available.lookup (j,!a.right,a.peer,a.user)=none) :
    (close v i a).result=fresh ∧ (close (close v i a) k b).result=connected i := by
  have honest : a.user∉v.corrupt := peers ▸ bc
  simp [close,ac,honest,ai,bi,first,op,users,peers]

end Foundations.AKEOnlineClassifier
