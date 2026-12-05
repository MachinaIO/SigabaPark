import Definitions.Def_Foundations_AKETwoExchange
import Definitions.Def_Foundations_AKEWireCheck

/-! # Seven-channel forward-secrecy experiment for AKE2
Compromise releases the long-term signing secret. A waiting instance retains
its private ephemeral decryption state. Honest users can open new sessions or
continue existing ones after compromise. The network log contains only the
role, public flows, status, and corrupt enrollment.
-/
namespace Foundations.AKETwoSessions
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKETwoExchange AKEWireCheck

structure Account where
  owner : AKETwoExchange.User
  signing : W
structure Instance where
  account : Account
  right : Bool
  started : ℕ
  running : Bool := true
  pending : Option (AKETwoExchange.First × W) := none
structure Store where
  authority : W × W
  users : List Account := []
  corrupt : List W := []
  exposed : List W := []
  sessions : List Instance := []
  ticks : ℕ := 0
  log : W := []

def userWire (u : AKETwoExchange.User) := encodeTuple [u.id,u.vk,u.stamp]
def readUser (w : W) : Option AKETwoExchange.User := do
  let [id,vk,z] ← fields 3 w | none
  return ⟨id,vk,z⟩
def firstWire (f : AKETwoExchange.First) := encodeTuple [f.pk,f.signature,userWire f.owner]
def readFirst (w : W) : Option AKETwoExchange.First := do
  let [pk,z,c] ← fields 3 w | none
  return ⟨pk,z,←readUser c⟩
def secondWire (r : Second) := encodeTuple [r.cipher,r.signature,userWire r.owner]
def readSecond (w : W) : Option Second := do
  let [c,z,v] ← fields 3 w | none
  return ⟨c,z,←readUser v⟩
def event (w : W) : Event := ⟨w,none⟩
def trace (s : Store) (w : W) := {s with log:=s.log++encodeTuple [w]}
def ids (s : Store) := s.users.map (fun u => u.owner.id)
def find (s : Store) (id : W) := s.users.find? (fun u => u.owner.id==id)
def exposure (s : Store) : Exposure := {honest:=ids s,corrupt:=s.corrupt,compromised:=s.exposed}
def idle (s : Store) := (event [],s)
noncomputable def enroll (g : Config) (s : Store) (id : W) :=
  if id∈ids s ∨ id∈s.corrupt then PMF.pure (idle s) else
  (Signature.keyGen g.s g.S).bind fun keys =>
    (Signature.sign g.a g.CA s.authority.2 (encodeTuple [id,keys.1])).map fun z =>
      (event [],{s with users:=⟨⟨id,keys.1,z⟩,keys.2⟩::s.users})
noncomputable def malicious (g : Config) (s : Store) (w : W) :=
  match fields 2 w with
  | some [id,vk] => if id∈ids s then PMF.pure (idle s) else
      (Signature.sign g.a g.CA s.authority.2 (encodeTuple [id,vk])).map fun z =>
        (event (userWire ⟨id,vk,z⟩),trace {s with corrupt:=id::s.corrupt} (encodeTuple [unary 0,id]))
  | _ => PMF.pure (idle s)
def compromise (s : Store) (id : W) :=
  match find s id with
  | none => idle s
  | some u => (event u.signing,{s with exposed:=id::s.exposed})
def opening (s : Store) (w : W) :=
  match fields 2 w with
  | some [id,[r]] => match find s id with
    | some u =>
      let ix := unary s.sessions.length
      (event ix,trace {s with sessions:=s.sessions++[(⟨u,r,s.ticks,true,none⟩ : Instance)]} (encodeTuple [unary 1,ix,[r]]))
    | none => idle s
  | _ => idle s

def write (s : Store) (i : ℕ) (st : Instance) (w out : W) (status : ℕ) :=
  trace {s with sessions:=s.sessions.set i st} (encodeTuple [unary 2,unary i,w,out,unary status])
def abort (s : Store) (i : ℕ) (st : Instance) (w : W) :=
  (event (encodeTuple [unary 1,[]]),write s i {st with running:=false,pending:=none} w [] 1)
def complete (s : Store) (i : ℕ) (st : Instance) (w out peer k : W) : Event × Store :=
  (⟨encodeTuple [unary 2,out],some ⟨i,st.account.owner.id,peer,st.right,st.started,k⟩⟩,
   write s i {st with running:=false,pending:=none} w out 2)
noncomputable def receive (g : Config) (s : Store) (i : ℕ) (st : Instance) (w : W) : PMF (Event × Store) :=
  if !st.running then PMF.pure (idle s) else if st.right then
    match readFirst w with
    | none => PMF.pure (abort s i st w)
    | some f => (answer g s.authority.1 st.account.owner st.account.signing f).map fun z =>
        match z with | none => abort s i st w | some (r,peer,k) => complete s i st w (secondWire r) peer k
  else match st.pending with
    | none => (start g st.account.owner st.account.signing).map fun z =>
      (event (encodeTuple [unary 0,firstWire z.1]),write s i {st with pending:=some z} w (firstWire z.1) 0)
    | some (f,sk) => match readSecond w with
      | none => PMF.pure (abort s i st w)
      | some r => (finish g s.authority.1 sk f r).map fun z =>
          match z with | none => abort s i st w | some (peer,k) => complete s i st w [] peer k

noncomputable def step (g : Config) (q : Fin 7 × W) (old : Store) : PMF (Event × Store) :=
  let s := {old with ticks:=old.ticks+1}
  if q.1=0 then enroll g s q.2 else if q.1=1 then malicious g s q.2 else
  if q.1=2 then PMF.pure (opening s q.2) else if q.1=5 then PMF.pure (compromise s q.2) else
  if q.1=3 then match fields 2 q.2 with
    | some [idx,w] => if idx=unary idx.length then match s.sessions[idx.length]? with
        | some st => receive g s idx.length st w
        | none => PMF.pure (idle s)
      else PMF.pure (idle s)
    | _ => PMF.pure (idle s)
  else PMF.pure (idle s)

noncomputable def driver (g : Config) : Driver Store where
  init := (Signature.keyGen g.a g.CA).map (fun keys => {authority:=keys})
  publicInput s := s.authority.1
  publicLog s := s.log
  exposure := exposure
  clock s := s.ticks
  step := step g

theorem leak (g : Config) (pf : Partner) (ideal : Bool) (s : Store) (rs : List Record) (id : W)
    (u : Account) (registered : find s id=some u) :
    deliver (driver g) pf (uniformWord g.keyLen) pfs ideal (5,id) (s,rs)=
      PMF.pure (u.signing,{s with ticks:=s.ticks+1,exposed:=id::s.exposed},rs) := by
  unfold deliver
  have found : find {s with ticks:=s.ticks+1} id=some u := registered
  simp [driver,step,compromise,found,event]

end Foundations.AKETwoSessions
