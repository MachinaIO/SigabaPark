import Definitions.Def_Foundations_AKEOnlineJournalLookup
import Definitions.Def_Foundations_AKEOnlineCipherHybrid

/-! Delivery for an unknown-key client. Its store omits an entire coordinate
of every registered credential. A successful waiting phase reads the public
ticket journal. Invalid or unissued tickets abort without a primitive call. -/
namespace Foundations.AKEOnlineBlindDelivery
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck
open AKETicketJournal AKETicketMiss AKEOnlinePublicJournal AKEOnlineCipherHybrid

def mask (mac : Bool) (k : Keys) : Keys :=
  if mac then ⟨k.enc,[]⟩ else ⟨[],k.auth⟩
abbrev Mask := W → Keys → Keys
def session (erase : Mask) (st : Session) := {st with longTerm:=erase st.user st.longTerm}
def store (erase : Mask) (s : Store) := {s with
  registry:=s.registry.map fun (p : W × Keys) => (p.1,erase p.1 p.2)
  sessions:=s.sessions.map (session erase)}
def answer (erase : Mask) (x : Event × Store) := (x.1,store erase x.2)
def publicKey (mac : Bool) (a : Attempt) :=
  publicIndex (credential mac a.st.longTerm) a.peer a.p a.q a.ticket

def resolve (s : Store) (a : Attempt) (k : Option W) :=
  match k with
  | none => abort s a.sid a.st a.wire
  | some key => completed s a.sid a.st a.wire a.peer key

noncomputable def runSession (n : ℕ) (s : Store) (i : ℕ) (st : Session) (w : W)
    (lookup : Attempt → Option W) : PMF (Event × Store) :=
  match st.phase with
  | .closed => PMF.pure (event [],s)
  | .beginSession => if st.right then
      match fields 2 w with
      | some [p,peer] => if p.length=n then (uniformWord n).map fun q =>
          running s i st (.rightWait peer p q) w (request peer st.user p q)
        else PMF.pure (abort s i st w)
      | _ => PMF.pure (abort s i st w)
    else (uniformWord n).map fun p => running s i st (.leftWait p) w (encodeTuple [p,st.user])
  | _ => PMF.pure (match pending n i st w with
      | none => abort s i st w
      | some a => resolve s a (lookup a))

noncomputable def route (n : ℕ) (s : Store) (w : W) (lookup : Attempt → Option W) :=
  match fields 2 w with
  | some [idx,msg] => if idx=unary idx.length then match s.sessions[idx.length]? with
      | some st => runSession n s idx.length st msg lookup
      | none => PMF.pure (event [],s)
    else PMF.pure (event [],s)
  | _ => PMF.pure (event [],s)

def secret (b : Book) (a : Attempt) := b.lookup (index a.st.longTerm a.peer a.p a.q a.ticket)
def tick (s : Store) := {s with ticks:=s.ticks+1}
def project (mac : Bool) (erase : Mask) (r : Event × Raw) := (r.1,store erase r.2.1,redact mac r.2.2)

private theorem short (g : Scheme) (n : ℕ) (s : Store) (b : Book) (i : ℕ) (st : Session) (w : W) :
    (match (pending n i st w).filter (fun a => (secret b a).isNone) with
     | some a => PMF.pure (abort s a.sid a.st a.wire)
     | none => receiveRaw g n s b i st w)=runSession n s i st w (secret b) := by
  cases ph : st.phase with
  | closed => simp [pending,ph,receiveRaw,runSession,deliverTo]
  | beginSession => simp [pending,ph,receiveRaw,runSession,deliverTo];rfl
  | leftWait p =>
    rcases h : fields 4 w with _ | ⟨_ | ⟨c,_ | ⟨tag,_ | ⟨peer,_ | ⟨q,_ | more⟩⟩⟩⟩⟩ <;>
      simp [pending,ph,receiveRaw,runSession,h]
    by_cases width : q.length=n <;> simp [width,secret,cached,resolve]
    cases hkey : b.lookup (index st.longTerm peer p q ⟨c,tag⟩) <;> simp [Option.filter,secret,resolve,cached,hkey]
  | rightWait peer p q =>
    rcases h : fields 2 w with _ | ⟨_ | ⟨c,_ | ⟨tag,_ | more⟩⟩⟩ <;>
      simp [pending,ph,receiveRaw,runSession,h]
    cases hkey : b.lookup (index st.longTerm peer p q ⟨c,tag⟩) <;> simp [Option.filter,secret,resolve,cached,hkey]

theorem port (g : Scheme) (T n : ℕ) (left right : Bool) (w : W) (s : Raw) :
    (machine g T n left right).step (3,w) s=
      (route n (tick s.1) w (secret s.2)).map (fun r => (r.1,r.2,s.2)) := by
  have primary : ∀ st, (raw g T n left right (3,w) st)=
      (routeRaw g n (tick st.1) st.2 w).map (fun r => (r.1,r.2,st.2)) := by
    intro st;simp [raw,tick]
  simp only [machine,missed,seen,show ¬((3 : Fin 7)≠3) by decide,ite_false,primary]
  rcases f : fields 2 w with _ | ⟨_ | ⟨idx,_ | ⟨msg,_ | more⟩⟩⟩ <;>
    simp [routeRaw,route,f]
  by_cases ok : idx=unary idx.length
  swap
  · simp only [if_neg ok,if_pos ok,Option.filter_none,PMF.pure_map]
  simp only [if_pos ok,if_neg (not_not_intro ok)]
  cases h : s.1.sessions[idx.length]? with
  | none => simp [tick,h]
  | some st =>
    simp only [tick,h,Option.bind_some]
    have eq := short g n (tick s.1) s.2 idx.length st msg
    dsimp only [tick] at eq
    rw [←eq]
    unfold secret
    cases (pending n idx.length st msg).filter (fun a => (s.2.lookup (index a.st.longTerm a.peer a.p a.q a.ticket)).isNone) <;> simp only [PMF.pure_map]

def hide (erase : Mask) (a : Attempt) := {a with st:=session erase a.st}

private theorem mask_pending (erase : Mask) (n i : ℕ) (st : Session) (w : W) :
    pending n i (session erase st) w=(pending n i st w).map (hide erase) := by
  cases ph : st.phase with
  | closed | beginSession => simp [pending,session,ph]
  | leftWait p =>
    rcases h : fields 4 w with _ | ⟨_ | ⟨c,_ | ⟨tag,_ | ⟨peer,_ | ⟨q,_ | more⟩⟩⟩⟩⟩ <;>
      simp [pending,session,ph,h]
    split <;> simp [hide,session,ph]
  | rightWait peer p q =>
    rcases h : fields 2 w with _ | ⟨_ | ⟨c,_ | ⟨tag,_ | more⟩⟩⟩ <;>
      simp [pending,session,ph,h,hide]

private theorem write_mask (erase : Mask) (s : Store) (i : ℕ) (st : Session) (f : Phase) (w out : W) (j : ℕ) :
    store erase (write s i st f w out j)=write (store erase s) i (session erase st) f w out j := by
  simp [write,trace,store,List.map_set,session]

private theorem act (erase : Mask) (s : Store) (a : Attempt) (k : Option W) :
    answer erase (resolve s a k)=resolve (store erase s) (hide erase a) k := by
  cases k <;> simp [answer,resolve,completed,abort,hide,session,write_mask]

private theorem transfer (erase : Mask) (n : ℕ) (s : Store) (i : ℕ) (st : Session) (w : W)
    (L R : Attempt → Option W)
    (same : ∀ a,pending n i st w=some a → R (hide erase a)=L a) :
    (runSession n s i st w L).map (answer erase) =
      runSession n (store erase s) i (session erase st) w R := by
  have closed : answer erase (abort s i st w) = abort (store erase s) i (session erase st) w := by
    simp [answer,abort,write_mask]
  have run (f : Phase) (out : W) :
      answer erase (running s i st f w out)=running (store erase s) i (session erase st) f w out := by
    simp [answer,running,write_mask]
  have waiting :
      (match pending n i (session erase st) w with
       | none => abort (store erase s) i (session erase st) w
       | some a => resolve (store erase s) a (R a)) =
      answer erase (match pending n i st w with
       | none => abort s i st w
       | some a => resolve s a (L a)) := by
    rw [mask_pending]
    cases h : pending n i st w with
    | none => exact closed.symm
    | some a => simp [same a h,act]
  cases ph : st.phase with
  | closed => simp [runSession,session,ph,answer]
  | leftWait p => simpa only [runSession,session,ph,PMF.pure_map] using congrArg PMF.pure waiting.symm
  | rightWait peer p q => simpa only [runSession,session,ph,PMF.pure_map] using congrArg PMF.pure waiting.symm
  | beginSession =>
    simp only [runSession,session,ph]
    split <;> repeat' split
    all_goals first | (rw [PMF.pure_map];apply congrArg;simpa [session,ph] using closed) | (rw [PMF.map_comp];congr 1;funext r;simpa [Function.comp_def,session,ph] using run _ _)

theorem attempt_session (n i : ℕ) (st : Session) (w : W) (a : Attempt) (h : pending n i st w=some a) : a.st=st := by
  unfold pending at h
  split at h
  next p phase =>
    rcases f : fields 4 w with _ | ⟨_ | ⟨c,_ | ⟨tag,_ | ⟨peer,_ | ⟨q,_ | more⟩⟩⟩⟩⟩ <;> simp [f] at h
    obtain ⟨_,rfl⟩ := h;rfl
  next peer p q phase =>
    rcases f : fields 2 w with _ | ⟨_ | ⟨c,_ | ⟨tag,_ | more⟩⟩⟩ <;> simp [f] at h
    cases h;rfl
  next => contradiction

theorem attempt_fields (n i : ℕ) (st : Session) (w : W) (a : Attempt) (h : pending n i st w=some a) : a.sid=i ∧ a.wire=w := by
  unfold pending at h
  split at h
  next p phase =>
    rcases f : fields 4 w with _ | ⟨_ | ⟨c,_ | ⟨tag,_ | ⟨peer,_ | ⟨q,_ | more⟩⟩⟩⟩⟩ <;> simp [f] at h
    obtain ⟨_,rfl⟩ := h;exact ⟨rfl,rfl⟩
  next peer p q phase =>
    rcases f : fields 2 w with _ | ⟨_ | ⟨c,_ | ⟨tag,_ | more⟩⟩⟩ <;> simp [f] at h
    cases h;exact ⟨rfl,rfl⟩
  next => contradiction

noncomputable def publicPort (mac : Bool) (n : ℕ) (w : W) (s : Store × PublicBook) :=
  (route n (tick s.1) w (fun a => s.2.lookup (publicKey mac a))).map (fun r => (r.1,r.2,s.2))

theorem delivery (mac : Bool) (erase : Mask) (keep : ∀ id k,credential mac (erase id k)=credential mac k)
    (g : Scheme) (T n : ℕ) (left right : Bool) (w : W) (s : Raw)
    (good : determines mac s.1.registry) (covered : covers s.1.registry s.2)
    (live : ∀ st∈s.1.sessions,registered s.1.registry st.longTerm) :
    (((machine g T n left right).step (3,w) s).map (project mac erase)) =
      publicPort mac n w (store erase s.1,redact mac s.2) := by
  have eq : (route n (tick s.1) w (secret s.2)).map (answer erase)=
      route n (tick (store erase s.1)) w (fun a => (redact mac s.2).lookup (publicKey mac a)) := by
    unfold route
    rcases f : fields 2 w with _ | ⟨_ | ⟨idx,_ | ⟨msg,_ | more⟩⟩⟩ <;> simp [f,answer] <;> try rfl
    by_cases ok : idx=unary idx.length
    swap
    · simp only [if_neg ok,PMF.pure_map];rfl
    simp only [if_pos ok]
    simp only [tick,store,List.getElem?_map]
    cases hit : s.1.sessions[idx.length]? with
    | none => simp [answer,store]
    | some st =>
      dsimp only [Option.map_some]
      apply transfer
      intro a ha
      have st_eq := attempt_session n idx.length st msg a ha
      have ok' : registered s.1.registry a.st.longTerm := st_eq ▸ live st (List.mem_of_getElem? hit)
      have law := AKEOnlinePublicJournal.lookup mac s.1.registry s.2
        (index a.st.longTerm a.peer a.p a.q a.ticket) good covered ok'
      change (redact mac s.2).lookup (publicIndex (credential mac (erase a.st.user a.st.longTerm)) a.peer a.p a.q a.ticket)=_
      rw [keep];exact law
  rw [port,publicPort,←eq,PMF.map_comp,PMF.map_comp];rfl

end Foundations.AKEOnlineBlindDelivery

