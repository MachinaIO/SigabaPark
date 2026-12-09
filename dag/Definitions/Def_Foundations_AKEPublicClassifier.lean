import Definitions.Def_Foundations_AKEOneSessions
import Definitions.Def_Foundations_AKERegistrationDomains

/-! # AKE1 partnering from the serialized public communication log
The classifier reads the same framed log that the session driver writes. It
tracks corrupt identities, responder session indices, first flights from left
sessions, and completed right sessions. A left completion uses the most recent
loosely matching right completion, with the same rule for every log length.
-/
namespace Foundations.AKEPublicClassifier
open SigabaNeo SigabaNeo.Tape.Prog Cslib AKEPartner AKEOneFlows AKEOnePartner AKEOneSessions Turing.MultiTapeTM

def scan (acc : W) : W → List W
  | [] => []
  | [true] => []
  | true::b::xs => scan (b::acc) xs
  | false::xs => acc.reverse::scan [] xs

private theorem frame_scan (acc x rest : W) :
    scan acc (frame x++rest)=(acc.reverse++x)::scan [] rest := by
  induction x generalizing acc with
  | nil => simp [scan]
  | cons b xs ih => simp [scan,ih,List.append_assoc]

theorem parse (rows : List W) : scan [] (encodeTuple rows)=rows := by
  induction rows with
  | nil => rfl
  | cons x xs ih => rw [encodeTuple_cons,frame_scan,ih];rfl

structure View where
  corrupt : List W := []
  right : List ℕ := []
  first : List (ℕ × First) := []
  seen : List Seen := []
  result : Class := vulnerable

noncomputable def receipt (v : View) (i : ℕ) (msg out : W) : View :=
  if i∈v.right then
    match firstOf msg,replyOf out with
    | some f,some r => {v with seen:=⟨i,flows f r⟩::v.seen,result:=responder v.corrupt f}
    | _,_ => {v with result:=vulnerable}
  else
    match v.first.lookup i,replyOf msg with
    | some f,some r => {v with result:=initiator v.seen f r}
    | _,_ => {v with result:=vulnerable}

noncomputable def next (v : View) (raw : W) : View :=
  match scan [] raw with
  | [[],id] => {v with corrupt:=id::v.corrupt}
  | [[true],sid,[true]] => {v with right:=sid.length::v.right}
  | [[true,true],sid,msg,out,status] =>
    if status=[] then
      match firstOf out with
      | some f => {v with first:=(sid.length,f)::v.first}
      | none => v
    else if status=[true,true] then receipt v sid.length msg out else v
  | _ => v

noncomputable def view (wire : W) := (scan [] wire).foldl next {}
noncomputable def classify (wire : W) := (view wire).result

theorem appended (rows : List W) (r : W) :
    view (encodeTuple rows++encodeTuple [r])=next (view (encodeTuple rows)) r := by
  have eq : encodeTuple (rows++[r])=encodeTuple rows++encodeTuple [r] := by simp [encodeTuple]
  rw [←eq]
  simp [view,parse,List.foldl_append]

theorem right_finish (rows : List W) (i : ℕ) (f : First) (r : Reply)
    (role : i∈(view (encodeTuple rows)).right) :
    let s := view (encodeTuple rows)
    let w := encodeTuple rows++encodeTuple [encodeTuple [unary 2,unary i,firstWord f,replyWord r,unary 2]]
    classify w=responder s.corrupt f ∧ (view w).seen=⟨i,flows f r⟩::s.seen := by
  dsimp only
  simp [classify,appended,next,parse,receipt,unary,role,(network_roundtrip f r).1,(network_roundtrip f r).2]

theorem left_finish (rows : List W) (i : ℕ) (f : First) (r : Reply)
    (role : i∉(view (encodeTuple rows)).right)
    (first : (view (encodeTuple rows)).first.lookup i=some f) :
    classify (encodeTuple rows++encodeTuple [encodeTuple [unary 2,unary i,replyWord r,[],unary 2]])=
      initiator (view (encodeTuple rows)).seen f r := by
  simp [classify,appended,next,parse,receipt,unary,role,first,(network_roundtrip f r).2]

/-- Classify two consecutive completions on the actual raw log after arbitrarily
many earlier events. The left role connects to the just-completed right role
even if older entries contain the same loose match. -/
theorem consecutive (rows : List W) (i j : ℕ) (f : First) (r : Reply)
    (right : j∈(view (encodeTuple rows)).right) (left : i∉(view (encodeTuple rows)).right)
    (ready : (view (encodeTuple rows)).first.lookup i=some f) :
    let firstFinish := encodeTuple [unary 2,unary j,firstWord f,replyWord r,unary 2]
    let secondFinish := encodeTuple [unary 2,unary i,replyWord r,[],unary 2]
    classify (encodeTuple (rows++[firstFinish]))=responder (view (encodeTuple rows)).corrupt f ∧
      classify (encodeTuple (rows++[firstFinish,secondFinish]))=connected j := by
  dsimp only
  simp [classify,view,parse,List.foldl_append,next,receipt,unary,view,parse] at right left ready ⊢
  simp [right,left,ready,(network_roundtrip f r).1,(network_roundtrip f r).2,initiator]

end Foundations.AKEPublicClassifier
