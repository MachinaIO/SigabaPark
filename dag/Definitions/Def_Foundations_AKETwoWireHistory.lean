import Definitions.Def_Foundations_AKETwoOrigin
import Definitions.Def_Foundations_AKEOnlineDriver

/-! # AKE2 signature history from the published wire log
Running first flights and successful responder outputs append signature
origin records. A left completion has no outgoing signed packet. The parser
recovers the actual typed messages from the canonical transcript, in order.
-/
namespace Foundations.AKETwoWireHistory
open SigabaNeo Cslib AKEPartner AKETwoExchange AKETwoSessions AKETwoOrigin AKEWireCheck

theorem user_parse (u : AKETwoExchange.User) : readUser (userWire u)=some u := by
  have e : fields 3 (userWire u)=some [u.id,u.vk,u.stamp] := AKEOnlineDriver.parse _
  simp [readUser,e]
theorem first_parse (f : AKETwoExchange.First) : readFirst (firstWire f)=some f := by
  have e : fields 3 (firstWire f)=some [f.pk,f.signature,userWire f.owner] := AKEOnlineDriver.parse _
  simp [readFirst,e,user_parse]
theorem second_parse (r : Second) : readSecond (secondWire r)=some r := by
  have e : fields 3 (secondWire r)=some [r.cipher,r.signature,userWire r.owner] := AKEOnlineDriver.parse _
  simp [readSecond,e,user_parse]

def emitted (row : W) : Option Emission := do
  let [kind,idx,msg,out,status] ← fields 5 row | none
  if kind≠unary 2 then none else
  if status=[] then return .first idx.length (←readFirst out)
  else if status=unary 2 then return .second idx.length (←readFirst msg) (←readSecond out)
  else none

def book (w : W) := (AKEPublicClassifier.scan [] w).filterMap emitted

theorem first_write (rows : List W) (s : Store) (i : ℕ) (st : Instance) (msg : W) (f : AKETwoExchange.First)
    (past : s.log=encodeTuple rows) :
    book (write s i st msg (firstWire f) 0).log=book s.log++[Emission.first i f] := by
  let row := encodeTuple [unary 2,unary i,msg,firstWire f,unary 0]
  have e : fields 5 row=some [unary 2,unary i,msg,firstWire f,unary 0] := AKEOnlineDriver.parse _
  change book (s.log++encodeTuple [row])=_
  rw [past,show encodeTuple rows++encodeTuple [row]=encodeTuple (rows++[row]) by simp [encodeTuple]]
  simp [book,AKEPublicClassifier.parse,emitted,e,first_parse,unary]

theorem second_write (rows : List W) (s : Store) (i : ℕ) (st : Instance)
    (f : AKETwoExchange.First) (r : Second) (past : s.log=encodeTuple rows) :
    book (write s i st (firstWire f) (secondWire r) 2).log=book s.log++[Emission.second i f r] := by
  let row := encodeTuple [unary 2,unary i,firstWire f,secondWire r,unary 2]
  have e : fields 5 row=some [unary 2,unary i,firstWire f,secondWire r,unary 2] := AKEOnlineDriver.parse _
  change book (s.log++encodeTuple [row])=_
  rw [past,show encodeTuple rows++encodeTuple [row]=encodeTuple (rows++[row]) by simp [encodeTuple]]
  simp [book,AKEPublicClassifier.parse,emitted,e,first_parse,second_parse,unary]

end Foundations.AKETwoWireHistory
