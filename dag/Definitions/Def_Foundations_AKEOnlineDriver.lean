import Definitions.Def_Foundations_AKEWireCheck
import Definitions.Def_Foundations_AKETicketMAC
import Definitions.Def_Foundations_AKETicketCPA

/-! # OnlineTTP on the adaptive Chapter 21 interface
The online TTP generates and stores the encryption and MAC keys at both
honest and corrupt registration. Only corrupt registration returns these
keys on the network interface. Each accepted TTP request samples a session
key and returns the two transmitted tickets. The communication log records
TTP traffic and user-instance status without exposing either session key.
-/
namespace Foundations.AKEOnlineDriver
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEWireCheck

inductive Phase where
  | beginSession
  | leftWait (rP : W)
  | rightWait (p rP rQ : W)
  | closed
structure Session where
  user : W
  longTerm : Keys
  right : Bool
  started : ℕ
  phase : Phase := .beginSession
structure Store where
  registry : List (W × Keys) := []
  honest : List W := []
  corrupt : List W := []
  sessions : List Session := []
  ticks : ℕ := 0
  log : W := []

def trace (s : Store) (entry : W) := {s with log:=s.log++encodeTuple [entry]}
def event (w : W) : Event := ⟨w,none⟩
def keyWord (k : Keys) := encodeTuple [k.enc,k.auth]
def ticketWord (t : Ticket) := encodeTuple [t.cipher,t.tag]
def longTicket (t : Ticket) (q rQ : W) := encodeTuple [t.cipher,t.tag,q,rQ]
def request (p q rP rQ : W) := encodeTuple [rP,rQ,p,q]
def pairWord (tQ tP : Ticket) (q rQ : W) := encodeTuple [ticketWord tQ,longTicket tP q rQ]

noncomputable def enroll (g : Scheme) (corrupt : Bool) (id : W) (s : Store) :=
  if id∈s.honest ∨ (!corrupt && s.corrupt.contains id) then PMF.pure (event [],s) else
  (uniformWord g.cipher.keyLen).bind fun e => (uniformWord g.mac.keyLen).map fun m =>
    let keys : Keys := ⟨e,m⟩
    let t := {s with registry:=(id,keys)::s.registry}
    if corrupt then
      (event (keyWord keys),trace {t with corrupt:=id::s.corrupt} (encodeTuple [unary 0,id]))
    else (event [],{t with honest:=id::s.honest})

def openSession (w : W) (s : Store) :=
  match fields 2 w with
  | some [id,[role]] =>
    if id∈s.honest then
      match s.registry.lookup id with
      | some keys =>
        let idx := unary s.sessions.length
        (event idx,trace {s with sessions:=s.sessions++[(⟨id,keys,role,s.ticks,.beginSession⟩ : Session)]}
          (encodeTuple [unary 1,idx,[role]]))
      | none => (event [],s)
    else (event [],s)
  | _ => (event [],s)

noncomputable def dispatchTTP (g : Scheme) (n : ℕ) (w : W) (s : Store) :=
  let result : PMF W := match fields 4 w with
    | some [rP,rQ,p,q] =>
      if rP.length=n ∧ rQ.length=n then
        match s.registry.lookup p,s.registry.lookup q with
        | some u,some v => (distribute g p q u v rP rQ).map (fun (z : W × Ticket × Ticket) => pairWord z.2.1 z.2.2 q rQ)
        | _,_ => PMF.pure []
      else PMF.pure []
    | _ => PMF.pure []
  result.map fun out => (event out,trace s (encodeTuple [unary 3,w,out]))

def write (s : Store) (i : ℕ) (st : Session) (phase : Phase) (inw out : W) (status : ℕ) :=
  trace {s with sessions:=s.sessions.set i {st with phase:=phase}}
    (encodeTuple [unary 2,unary i,inw,out,unary status])

def running (s : Store) (i : ℕ) (st : Session) (phase : Phase) (inw out : W) :=
  (event (encodeTuple [unary 0,out]),write s i st phase inw out 0)
def abort (s : Store) (i : ℕ) (st : Session) (w : W) :=
  (event (encodeTuple [unary 1,[]]),write s i st .closed w [] 1)
def completed (s : Store) (i : ℕ) (st : Session) (w peer k : W) : Event × Store :=
  (⟨encodeTuple [unary 2,[]],some ⟨i,st.user,peer,st.right,st.started,k⟩⟩,write s i st .closed w [] 2)

noncomputable def consume (g : Scheme) (s : Store) (i : ℕ) (st : Session) (w peer rP rQ : W) (t : Ticket) :=
  (AKEOnlineTickets.read g st.longTerm peer rP rQ t).map fun z =>
    match z with | some k => completed s i st w peer k | none => abort s i st w

noncomputable def deliverTo (g : Scheme) (n : ℕ) (s : Store) (i : ℕ) (st : Session) (w : W) :=
  match st.phase with
  | .closed => PMF.pure (event [],s)
  | .beginSession =>
    if st.right then
      match fields 2 w with
      | some [rP,p] => if rP.length=n then (uniformWord n).map fun rQ =>
          running s i st (.rightWait p rP rQ) w (request p st.user rP rQ)
        else PMF.pure (abort s i st w)
      | _ => PMF.pure (abort s i st w)
    else (uniformWord n).map fun rP => running s i st (.leftWait rP) w (encodeTuple [rP,st.user])
  | .rightWait peer rP rQ =>
    match fields 2 w with
    | some [c,t] => consume g s i st w peer rP rQ ⟨c,t⟩
    | _ => PMF.pure (abort s i st w)
  | .leftWait rP =>
    match fields 4 w with
    | some [c,t,q,rQ] => if rQ.length=n then consume g s i st w q rP rQ ⟨c,t⟩ else PMF.pure (abort s i st w)
    | _ => PMF.pure (abort s i st w)

noncomputable def step (g : Scheme) (n : ℕ) (q : Fin 7 × W) (old : Store) : PMF (Event × Store) :=
  let s := {old with ticks:=old.ticks+1}
  if q.1=0 then enroll g false q.2 s else
  if q.1=1 then enroll g true q.2 s else
  if q.1=2 then PMF.pure (openSession q.2 s) else
  if q.1=3 then
    match fields 2 q.2 with
    | some [idx,w] => if idx=unary idx.length then
        match s.sessions[idx.length]? with
        | some st => deliverTo g n s idx.length st w
        | none => PMF.pure (event [],s)
      else PMF.pure (event [],s)
    | _ => PMF.pure (event [],s)
  else if q.1=4 then dispatchTTP g n q.2 s else PMF.pure (event [],s)

noncomputable def driver (g : Scheme) (n : ℕ) : Driver Store where
  init := PMF.pure {}
  publicInput _ := []
  publicLog s := s.log
  clock s := s.ticks
  exposure s := {honest:=s.honest,corrupt:=s.corrupt}
  step := step g n

theorem parse (xs : List W) : fields xs.length (encodeTuple xs)=some xs := by
  rw [canonical];exact CPACipher.decodeArgs_encodeTuple xs

theorem ttp (g : Scheme) (n : ℕ) (s : Store) (p q rP rQ : W) (u v : Keys)
    (lp : rP.length=n) (lq : rQ.length=n) (kp : s.registry.lookup p=some u) (kq : s.registry.lookup q=some v) :
    dispatchTTP g n (request p q rP rQ) s=(distribute g p q u v rP rQ).map (fun z =>
      let w := request p q rP rQ
      let out := pairWord z.2.1 z.2.2 q rQ
      (event out,trace s (encodeTuple [unary 3,w,out]))) := by
  have parse' : fields 4 (request p q rP rQ)=some [rP,rQ,p,q] := parse _
  simp only [dispatchTTP,parse',lp,lq,and_self,ite_true,kp,kq,PMF.map_comp];rfl

end Foundations.AKEOnlineDriver
