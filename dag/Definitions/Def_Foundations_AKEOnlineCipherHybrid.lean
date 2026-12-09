import Definitions.Def_Foundations_AKEOnlineHybridIssuer

/-! # Seven-channel OnlineTTP ciphertext hybrids with journal lookup
A delivery of a missing ticket aborts before any cipher or MAC operation.
Issuance uses two independently selectable left-or-right ports. Switching
both ports to genuine encryption gives the full guarded experiment for
each adversarial clock, partner classifier, and choice of effective keys.
-/
namespace Foundations.AKEOnlineCipherHybrid
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck
open AKETicketJournal AKEJournalHost AKEOnlineHybridIssuer AKETicketMiss

abbrev Raw := Store × Book
def project {g : Scheme} (s : Host g) : Raw := (s.1,s.2.val)

noncomputable def receiveRaw (g : Scheme) (n : ℕ) (s : Store) (b : Book) (i : ℕ) (st : Session) (w : W) :=
  match st.phase with
  | .rightWait peer p q => match fields 2 w with
    | some [c,t] => cached g b s i st w peer p q ⟨c,t⟩
    | _ => PMF.pure (abort s i st w)
  | .leftWait p => match fields 4 w with
    | some [c,t,peer,q] => if q.length=n then cached g b s i st w peer p q ⟨c,t⟩ else PMF.pure (abort s i st w)
    | _ => PMF.pure (abort s i st w)
  | _ => deliverTo g n s i st w

noncomputable def routeRaw (g : Scheme) (n : ℕ) (s : Store) (b : Book) (w : W) :=
  match fields 2 w with
  | some [idx,msg] => if idx=unary idx.length then match s.sessions[idx.length]? with
      | some st => receiveRaw g n s b idx.length st msg
      | none => PMF.pure (event [],s)
    else PMF.pure (event [],s)
  | _ => PMF.pure (event [],s)

noncomputable def raw (g : Scheme) (T n : ℕ) (left right : Bool) (q : Fin 7 × W) (h : Raw) :=
  let s := {h.1 with ticks:=h.1.ticks+1}
  if q.1=4 then issueWith g T n (samples g s left right) q.2 s h.2 else
    (if q.1=3 then routeRaw g n s h.2 q.2 else AKEOnlineDriver.step g n q h.1).map
      (fun z => (z.1,(z.2,h.2)))

theorem genuineStep (g : Scheme) (T n : ℕ) (C : Context g T n) (q : Fin 7 × W) (s : Host g) :
    (AKEJournalHost.step g T n C q s).map (fun r => (r.1,project r.2))=raw g T n false false q (project s) := by
  by_cases t : q.1=4
  · change (AKEJournalHost.step g T n C q s).map (@AKEOnlineHybridIssuer.forget g)=_
    simp only [AKEJournalHost.step,raw,t,ite_true,project,genuine]
    congr 1
    funext p q u v a b
    exact (initial g _ p q u v a b C.keys).symm
  · by_cases d : q.1=3 <;>
      simp [AKEJournalHost.step,raw,t,d,forget,project,PMF.map_comp,Function.comp_def] <;> rfl

def missed (n : ℕ) (query : Fin 7 × W) (h : Raw) :=
  (seen n query h.1).filter (fun a => (h.2.lookup (index a.st.longTerm a.peer a.p a.q a.ticket)).isNone)

noncomputable def machine (g : Scheme) (T n : ℕ) (left right : Bool) : Driver Raw where
  init := PMF.pure ({},[])
  publicInput _ := []
  publicLog h := h.1.log
  exposure h := {honest:=h.1.honest,corrupt:=h.1.corrupt}
  clock h := h.1.ticks
  step query h :=
    match missed n query h with
    | none => raw g T n left right query h
    | some a =>
      let v := abort {h.1 with ticks:=h.1.ticks+1} a.sid a.st a.wire
      PMF.pure (v.1,v.2,h.2)

theorem simulation (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal : Bool)
    (query : Fin 7 × W) (s : AKETicketGuard.Full g) :
    (AKETicketRefusal.guarded g T n C pf ideal query s).map
      (fun r => (r.1,AKEGameProjection.records project r.2))=
      deliver (machine g T n false false) pf (uniformWord g.keyLen) static ideal query
        (AKEGameProjection.records project s) := by
  have eq : missed n query (project s.1)=missing n query s.1 := rfl
  have visible (x : Host g) :
      (driver g T n C).publicLog x=(machine g T n false false).publicLog (project x) ∧
      (driver g T n C).exposure x=(machine g T n false false).exposure (project x) ∧
      (driver g T n C).clock x=(machine g T n false false).clock (project x) := ⟨rfl,rfl,rfl⟩
  unfold AKETicketRefusal.guarded
  cases h : missing n query s.1 with
  | none =>
    apply AKEGameProjection.call (driver g T n C) _ project _ _ _ _ _ _ _ _ visible
    simp only [machine,eq,h]; simpa only [AKEJournalHost.driver,AKEOnlineHybridIssuer.forget,project] using genuineStep g T n C query s.1
  | some a =>
    unfold AKETicketGuard.finish
    apply AKEGameProjection.call _ _ project _ _ _ _ _ _ _
    · simp only [machine,eq,h,PMF.pure_map];rfl
    · exact visible

theorem experiment_eq (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n)
    (pf : Partner) (ideal : Bool) (params : W) :
    (A.runWith (AKETicketRefusal.guarded g A.time n C pf ideal) (encodeTuple [params,[]])
      ((({},empty g),[]) : AKETicketGuard.Full g)).map Prod.fst=
      experiment (machine g A.time n false false) pf (uniformWord g.keyLen) static ideal A params := by
  have law := Relay.runWith_stateMap (AKETicketRefusal.guarded g A.time n C pf ideal)
    (deliver (machine g A.time n false false) pf (uniformWord g.keyLen) static ideal)
    (AKEGameProjection.records project) (fun q s => (simulation g A.time n C pf ideal q s).symm)
    (A.machine.runOracle A.time (encodeTuple [params,[]])) ((({},empty g),[]) : AKETicketGuard.Full g)
  simpa [experiment,machine,Machine.runWith,AKEGameProjection.records,project,empty,
    PMF.map_comp,Function.comp_def] using (congrArg (PMF.map Prod.fst) law).symm

end Foundations.AKEOnlineCipherHybrid
