import Definitions.Def_Foundations_AKEOnePartner
import Definitions.Def_Foundations_AKEExperiment

/-! # Static AKE1 challenger with adversarial scheduling and registration
Sessions are numbered by creation order. Registration of a corrupt identity
accepts adversary-chosen public keys without a proof of possession. The public
transcript carries a status tag and network words but omits session keys.
-/
namespace Foundations.AKEOneSessions
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOnePartner

structure User where
  cert : Cert
  decryptKey : W
  signKey : W

structure Instance where
  user : User
  right : Bool
  started : ℕ
  running : Bool := true
  first : Option First := none

structure State where
  authority : W × W
  users : List User := []
  corrupt : List W := []
  sessions : List Instance := []
  ticks : ℕ := 0
  log : W := []

def certWord (c : Cert) := encodeTuple [c.owner.id,c.owner.ek,c.owner.vk,c.stamp]
noncomputable def certOf (w : W) : Option Cert := do
  let args ← decodeArgs 4 w
  match args with | [u,e,v,s] => some ⟨⟨u,e,v⟩,s⟩ | _ => none

def firstWord (f : First) := encodeTuple [f.nonce,certWord f.cert]
noncomputable def firstOf (w : W) : Option First := do
  let args ← decodeArgs 2 w
  match args with | [n,c] => return ⟨n,← certOf c⟩ | _ => none

def replyWord (r : Reply) := encodeTuple [r.cipher,r.signature,certWord r.cert]
noncomputable def replyOf (w : W) : Option Reply := do
  let args ← decodeArgs 3 w
  match args with | [c,z,a] => return ⟨c,z,← certOf a⟩ | _ => none

def event (w : W) : Event := ⟨w,none⟩
def trace (s : State) (w : W) := {s with log:=s.log++encodeTuple [w]}
def ids (s : State) := s.users.map (fun u => u.cert.owner.id)
def exposure (s : State) : Exposure := {honest:=ids s,corrupt:=s.corrupt}
noncomputable def rejected (s : State) : PMF (Event × State) := PMF.pure (event [],s)

noncomputable def register (g : Config) (id : W) (s : State) : PMF (Event × State) :=
  if id∈ids s ∨ id∈s.corrupt then rejected s else
  (PKE.keyGen g.e g.E).bind fun ek => (Signature.keyGen g.s g.S).bind fun vk =>
    (issue g s.authority.2 ⟨id,ek.1,vk.1⟩).map (fun c =>
      (event [],{s with users:=⟨c,ek.2,vk.2⟩::s.users}))

noncomputable def malicious (g : Config) (q : W) (s : State) : PMF (Event × State) :=
  match decodeArgs 3 q with
  | some [id,e,v] =>
    if id∈ids s then rejected s else
      (issue g s.authority.2 ⟨id,e,v⟩).map (fun c =>
        (event (certWord c),trace {s with corrupt:=id::s.corrupt} (encodeTuple [unary 0,id])))
  | _ => rejected s

noncomputable def openSession (q : W) (s : State) : PMF (Event × State) :=
  match decodeArgs 2 q with
  | some [id,[role]] =>
    match s.users.find? (fun u => u.cert.owner.id==id) with
    | none => rejected s
    | some u =>
      let idx := unary s.sessions.length
      PMF.pure (event idx,trace {s with sessions:=s.sessions++[⟨u,role,s.ticks,true,none⟩]}
        (encodeTuple [unary 1,idx,[role]]))
  | _ => rejected s

def update (s : State) (i : ℕ) (st : Instance) (msg out : W) (status : ℕ) :=
  trace {s with sessions:=s.sessions.set i st}
    (encodeTuple [unary 2,unary i,msg,out,unary status])

noncomputable def stop (s : State) (i : ℕ) (st : Instance) (msg : W) : PMF (Event × State) :=
  PMF.pure (event (encodeTuple [unary 1,[]]),update s i {st with running:=false} msg [] 1)

def finish (s : State) (i : ℕ) (st : Instance) (msg out peer k : W) : Event × State :=
  (⟨encodeTuple [unary 2,out],some ⟨i,st.user.cert.owner.id,peer,st.right,st.started,k⟩⟩,
   update s i {st with running:=false} msg out 2)

noncomputable def deliverTo (g : Config) (nonceLen : ℕ) (s : State) (i : ℕ) (st : Instance)
    (msg : W) : PMF (Event × State) :=
  if !st.running then rejected s else
  if st.right then
    match firstOf msg with
    | none => stop s i st msg
    | some f => if f.nonce.length≠nonceLen then stop s i st msg else (respond g s.authority.1 st.user.signKey f.nonce st.user.cert f.cert).bind fun r =>
      match r with
      | none => stop s i st msg
      | some (reply,peer,k) => PMF.pure (finish s i st msg (replyWord reply) peer k)
  else match st.first with
  | none => (uniformWord nonceLen).map fun nonce =>
    let f := (⟨nonce,st.user.cert⟩ : First)
    (event (encodeTuple [unary 0,firstWord f]),update s i {st with first:=some f} msg (firstWord f) 0)
  | some f =>
    match replyOf msg with
    | none => stop s i st msg
    | some r => (accept g s.authority.1 st.user.decryptKey f.nonce st.user.cert.owner.id r).bind fun ans =>
      match ans with
      | none => stop s i st msg
      | some (peer,k) => PMF.pure (finish s i st msg [] peer k)

noncomputable def step (g : Config) (n : ℕ) (query : Fin 7 × W) (old : State) : PMF (Event × State) :=
  let s := {old with ticks:=old.ticks+1}
  if query.1=0 then register g query.2 s else
  if query.1=1 then malicious g query.2 s else
  if query.1=2 then openSession query.2 s else
  if query.1=3 then
    match decodeArgs 2 query.2 with
    | some [idx,msg] => if idx=unary idx.length then
        match s.sessions[idx.length]? with | some st => deliverTo g n s idx.length st msg | none => rejected s
      else rejected s
    | _ => rejected s
  else rejected s

noncomputable def driver (g : Config) (nonceLen : ℕ) : Driver State where
  init := (Signature.keyGen g.a g.CA).map fun keys => {authority:=keys}
  publicInput s := s.authority.1
  step := step g nonceLen
  publicLog s := s.log
  exposure := exposure
  clock s := s.ticks

theorem cert_roundtrip (c : Cert) : certOf (certWord c)=some c := by
  have h := CPACipher.decodeArgs_encodeTuple [c.owner.id,c.owner.ek,c.owner.vk,c.stamp]
  change decodeArgs 4 _ = _ at h
  simp [certOf,certWord,h]

theorem network_roundtrip (f : First) (r : Reply) :
    firstOf (firstWord f)=some f ∧ replyOf (replyWord r)=some r := by
  have a := CPACipher.decodeArgs_encodeTuple [f.nonce,certWord f.cert]
  have b := CPACipher.decodeArgs_encodeTuple [r.cipher,r.signature,certWord r.cert]
  change decodeArgs 2 _ = _ at a
  change decodeArgs 3 _ = _ at b
  simp [firstOf,firstWord,replyOf,replyWord,a,b,cert_roundtrip]

theorem finish_log (s : State) (i : ℕ) (st : Instance) (msg out pid k pid' k' : W) :
    (finish s i st msg out pid k).2=(finish s i st msg out pid' k').2 ∧
    (finish s i st msg out pid k).1.output=(finish s i st msg out pid' k').1.output := by
  exact ⟨rfl,rfl⟩

end Foundations.AKEOneSessions
