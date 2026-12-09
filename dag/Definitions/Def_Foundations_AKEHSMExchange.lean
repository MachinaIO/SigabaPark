import Definitions.Def_Foundations_AKETwoWireHistory
import Definitions.Def_Foundations_AKEHSMInstruction
import Definitions.Def_Foundations_AE

/-! # Three-flight AKE3 and AKE4 user exchanges
The responder retains its sampled key until the final flight. AKE3 sends
certificates in the clear and signs the peer identity. AKE4 samples two
additional keys, encrypts both authenticators and checks both decryption
verdicts. All signatures use the direction-tagged HSM request encoding.
-/
namespace Foundations.AKEHSMExchange
open SigabaNeo Cslib AKEPartner AKEOneFlows AKEWireCheck AKETwoExchange AKETwoSessions
open AKEHSMPrequery (signWord)

inductive Protocol where
  | three
  | four (params : Cipher.Params) (impl : Impl AE.sig)

def hidden : Protocol → Bool | .three => false | .four .. => true

inductive Wait where
  | left (pk secret : W)
  | rightThree (pk cipher key : W) (peer : AKETwoExchange.User)
  | rightFour (pk cipher key confirm : W)

inductive Result where
  | abort
  | wait (out : W) (state : Wait)
  | done (out peer key : W)

def authWord (u : AKETwoExchange.User) (sig : W) := encodeTuple [sig,userWire u]
def parseAuth (w : W) : Option (W × AKETwoExchange.User) := do
  let [sig,cert] ← fields 2 w | none
  return (sig,←readUser cert)

noncomputable def verifies (g : Config) (avk : W) (u : AKETwoExchange.User) (msg sig : W) :=
  (certified g avk u).bind fun ca =>
    if ca=[true] then (Signature.verify g.s g.S u.vk msg sig).map (·==[true]) else PMF.pure false

noncomputable def opening (g : Config) (v : Protocol) (u : Account) :=
  (PKE.keyGen g.e g.E).map fun ks => Result.wait
    (if hidden v then ks.1 else encodeTuple [ks.1,userWire u.owner]) (.left ks.1 ks.2)

noncomputable def preparation (g : Config) (v : Protocol) (error avk : W) (u : Account) (w : W) : PMF (AKEHSMInstruction.Cmd Result) :=
  match v with
  | .three =>
    match fields 2 w with
    | some [pk,cert] => match readUser cert with
      | some p => (certified g avk p).bind fun ok => if ok=[true] then
          (uniformWord g.keyLen).map fun k => .crypt pk k fun c =>
            if c=error then PMF.pure .abort else
            (Signature.sign g.s g.S u.signing (signWord false false pk c p.id)).map fun t =>
              .wait (secondWire ⟨c,t,u.owner⟩) (.rightThree pk c k p)
        else PMF.pure (.plain (PMF.pure .abort))
      | none => PMF.pure (.plain (PMF.pure .abort))
    | _ => PMF.pure (.plain (PMF.pure .abort))
  | .four p I =>
    (uniformWord g.keyLen).bind fun k => (uniformWord p.keyLen).bind fun k1 => (uniformWord p.keyLen).map fun k2 =>
    .crypt w (encodeTuple [k,k1,k2]) fun c => if c=error then PMF.pure .abort else
    (Signature.sign g.s g.S u.signing (signWord true false w c [])).bind fun t =>
    (AE.enc p I k1 (authWord u.owner t)).map fun c1 => .wait (encodeTuple [c,c1]) (.rightFour w c k k2)

noncomputable def respond (g : Config) (v : Protocol) (error avk : W) (u : Account) (w : W) :=
  (preparation g v error avk u w).bind (AKEHSMInstruction.eval g.e g.E)

noncomputable def openAuth (p : Cipher.Params) (I : Impl AE.sig) (k c : W) :=
  (AE.dec p I k c).map fun r => if AE.AcceptsMsg p r then parseAuth r.2 else none

noncomputable def acceptLeft (g : Config) (v : Protocol) (avk : W) (u : Account) (pk sk w : W) : PMF Result :=
  match v with
  | .three => match readSecond w with
    | none => PMF.pure .abort
    | some r =>
      (verifies g avk r.owner (signWord false false pk r.cipher u.owner.id) r.signature).bind fun ok =>
        if ok then (PKE.dec g.e g.E sk r.cipher).bind fun raw =>
          match PKE.decodeResult g.e raw with
          | some k => if k.length=g.keyLen then
              (Signature.sign g.s g.S u.signing (signWord false true pk r.cipher r.owner.id)).map fun t =>
                .done t r.owner.id k
            else PMF.pure .abort
          | none => PMF.pure .abort
        else PMF.pure .abort
  | .four p I => match fields 2 w with
    | some [c,c1] =>
      (PKE.dec g.e g.E sk c).bind fun raw =>
      match (PKE.decodeResult g.e raw).bind (fields 3) with
      | some [k,k1,k2] => if k.length=g.keyLen ∧ k1.length=p.keyLen ∧ k2.length=p.keyLen then
        (openAuth p I k1 c1).bind fun a => match a with
        | some (t,peer) =>
          (verifies g avk peer (signWord true false pk c []) t).bind fun ok => if ok then
            (Signature.sign g.s g.S u.signing (signWord true true pk c [])).bind fun z =>
            (AE.enc p I k2 (authWord u.owner z)).map fun c2 => .done c2 peer.id k
          else PMF.pure .abort
        | none => PMF.pure .abort
        else PMF.pure .abort
      | _ => PMF.pure .abort
    | _ => PMF.pure .abort

noncomputable def resume (g : Config) (v : Protocol) (avk : W) (u : Account) (st : Wait) (w : W) : PMF Result :=
  match st,v with
  | .left pk sk,_ => acceptLeft g v avk u pk sk w
  | .rightThree pk c k p,.three =>
    (Signature.verify g.s g.S p.vk (signWord false true pk c u.owner.id) w).map fun ok =>
      if ok=[true] then .done [] p.id k else .abort
  | .rightFour pk c k k2,.four p I =>
    (openAuth p I k2 w).bind fun a => match a with
    | none => PMF.pure .abort
    | some (t,peer) => (verifies g avk peer (signWord true true pk c []) t).map fun ok =>
        if ok then .done [] peer.id k else .abort
  | _,_ => PMF.pure .abort

theorem certificate_wire (u : AKETwoExchange.User) (sig : W) : parseAuth (authWord u sig)=some (sig,u) := by
  have eq : fields 2 (authWord u sig)=some [sig,userWire u] := AKEOnlineDriver.parse _
  simp [parseAuth,eq,AKETwoWireHistory.user_parse]

end Foundations.AKEHSMExchange
