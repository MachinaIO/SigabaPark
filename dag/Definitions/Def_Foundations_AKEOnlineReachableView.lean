import Definitions.Def_Foundations_AKEOnlineClassifier
import Definitions.Def_Foundations_AKEOnlinePartnerKeys

/-! Synchronization of the public transcript with the private OnlineTTP
state. A waiting obligation is indexed by physical session id. -/
namespace Foundations.AKEOnlineReachableView
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver
open AKEOnlineClassifier AKEOnlinePublicIssuer AKEWireCheck

def visible (s : Store) : View := (AKEPublicClassifier.scan [] s.log).foldl next {}
def waitFor (st : Session) : Option Waiting :=
  match st.phase with
  | .leftWait p => some (.left st.user p)
  | .rightWait peer p q => some (.right peer st.user p q)
  | _ => none

structure Good (s : Store) : Prop where
  canonical : ∃ xs,s.log=encodeTuple xs
  corrupt : (visible s).corrupt=s.corrupt
  waiting : ∀ i st w,s.sessions[i]?=some st → waitFor st=some w →
    (visible s).waiting.lookup i=some w

theorem empty : Good ({} : Store) := ⟨⟨[],rfl⟩,rfl,by simp⟩

theorem append (s : Store) (row : W) (canon : ∃ xs,s.log=encodeTuple xs) :
    visible (trace s row)=next (visible s) row := by
  obtain ⟨xs,h⟩ := canon
  have eq : (trace s row).log=encodeTuple (xs++[row]) := by simp [trace,h,encodeTuple,List.flatMap_append]
  simp [visible,eq,h,AKEPublicClassifier.parse]

private theorem scan_left (v : View) (i : ℕ) (inp user p : W) :
    next v (encodeTuple [unary 2,unary i,inp,encodeTuple [p,user],unary 0]) =
      {v with waiting:=(i,.left user p)::v.waiting} := by
  simp [next,AKEPublicClassifier.parse,fields,unary]

private theorem scan_right (v : View) (i : ℕ) (inp peer user p q : W) :
    next v (encodeTuple [unary 2,unary i,inp,request peer user p q,unary 0]) =
      {v with waiting:=(i,.right peer user p q)::v.waiting} := by
  simp [next,AKEPublicClassifier.parse,fields,unary,request]

private theorem close_rosters (v : View) (i : ℕ) (c : Claim) :
    (close v i c).waiting=v.waiting ∧ (close v i c).corrupt=v.corrupt := by
  unfold close
  repeat' first | split | dsimp only
  all_goals exact ⟨rfl,rfl⟩

private theorem scan_end (v : View) (i : ℕ) (inp : W) (done : Bool) :
    let v' := next v (encodeTuple [unary 2,unary i,inp,[],unary (if done then 2 else 1)])
    v'.waiting=v.waiting ∧ v'.corrupt=v.corrupt := by
  cases done
  · simp [next,AKEPublicClassifier.parse,unary]
  · simp [next,AKEPublicClassifier.parse,unary]
    split
    · exact close_rosters ..
    · exact ⟨rfl,rfl⟩

private theorem writeGood (s : Store) (i : ℕ) (st : Session) (f : Phase) (inp out : W) (j : ℕ)
    (old : Good s)
    (hc : (next (visible s) (encodeTuple [unary 2,unary i,inp,out,unary j])).corrupt=s.corrupt)
    (hs : ∀ k u w,(s.sessions.set i {st with phase:=f})[k]?=some u → waitFor u=some w →
      (next (visible s) (encodeTuple [unary 2,unary i,inp,out,unary j])).waiting.lookup k=some w) :
    Good (write s i st f inp out j) := by
  obtain ⟨xs,h⟩ := old.canonical
  refine ⟨⟨xs++[encodeTuple [unary 2,unary i,inp,out,unary j]],?_⟩,?_,?_⟩
  · simp [write,trace,h,encodeTuple,List.flatMap_append]
  · rw [write,append {s with sessions:=s.sessions.set i {st with phase:=f}} _ ⟨xs,h⟩];exact hc
  · intro k u w hk hw
    rw [write,append {s with sessions:=s.sessions.set i {st with phase:=f}} _ ⟨xs,h⟩]
    exact hs k u w hk hw

theorem finish (s : Store) (i : ℕ) (st : Session) (inp : W) (done : Bool) (old : Good s) :
    Good (write s i st .closed inp [] (if done then 2 else 1)) := by
  obtain ⟨hw,hc⟩ := scan_end (visible s) i inp done
  apply writeGood _ _ _ _ _ _ _ old (hc.trans old.corrupt)
  intro k u w hk hu
  rw [hw]
  by_cases eq : i=k
  · subst k
    simp [List.getElem?_set] at hk
    obtain ⟨_,rfl⟩ := hk
    contradiction
  · exact old.waiting _ _ _ (by simpa [List.getElem?_set,eq,Ne.symm eq] using hk) hu

private theorem runningGood (s : Store) (i : ℕ) (st : Session) (f : Phase) (inp out : W) (w : Waiting)
    (old : Good s) (phase : waitFor {st with phase:=f}=some w)
    (scan : next (visible s) (encodeTuple [unary 2,unary i,inp,out,unary 0])=
      {visible s with waiting:=(i,w)::(visible s).waiting}) :
    Good (write s i st f inp out 0) := by
  apply writeGood _ _ _ _ _ _ _ old (scan ▸ old.corrupt)
  intro k u a hk ha
  rw [scan]
  by_cases eq : i=k
  · subst k
    simp [List.getElem?_set] at hk
    obtain ⟨_,rfl⟩ := hk
    replace ha := phase.symm.trans ha
    cases ha;simp
  · simpa [List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm eq)] using
      old.waiting k u a (by simpa [List.getElem?_set,eq,Ne.symm eq] using hk) ha

theorem left (s : Store) (i : ℕ) (st : Session) (inp p : W) (old : Good s) :
    Good (running s i st (.leftWait p) inp (encodeTuple [p,st.user])).2 :=
  runningGood _ _ _ _ _ _ _ old rfl (scan_left ..)

theorem right (s : Store) (i : ℕ) (st : Session) (inp peer p q : W) (old : Good s) :
    Good (running s i st (.rightWait peer p q) inp (request peer st.user p q)).2 :=
  runningGood _ _ _ _ _ _ _ old rfl (scan_right ..)

theorem update (s t : Store) (old : Good s) (log : t.log=s.log) (bad : t.corrupt=s.corrupt)
    (sessions : t.sessions=s.sessions) : Good t := by
  obtain ⟨xs,h⟩ := old.canonical
  have v : visible t=visible s := by simp [visible,log]
  exact ⟨⟨xs,log.trans h⟩,v ▸ old.corrupt.trans bad.symm,fun i st w hi hw =>
    v ▸ old.waiting _ _ _ (sessions ▸ hi) hw⟩

theorem traced (s t : Store) (row : W) (old : Good s) (log : t.log=s.log)
    (bad : (next (visible s) row).corrupt=t.corrupt)
    (sess : ∀ i u w,t.sessions[i]?=some u → waitFor u=some w →
      (next (visible s) row).waiting.lookup i=some w) : Good (trace t row) := by
  obtain ⟨xs,h⟩ := old.canonical
  have v : visible (trace t row)=next (visible s) row := by
    rw [append _ _ ⟨_,log.trans h⟩];simp [visible,log]
  refine ⟨⟨xs++[row],by simp [trace,log,h,encodeTuple,List.flatMap_append]⟩,?_,?_⟩
  · rw [v];exact bad
  · intro i u w hi hw;rw [v];exact sess _ _ _ hi hw

theorem enrolled (g : Scheme) (s : Store) (flag : Bool) (id : W) (old : Good s)
    (z : Event × Store) (hz : z∈(enroll g flag id s).support) : Good z.2 := by
  unfold enroll at hz
  split at hz
  · rw [PMF.mem_support_pure_iff] at hz;subst z;exact old
  · obtain ⟨e,_,hm⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hm
    cases flag
    · exact update s _ old rfl rfl rfl
    · apply traced s _ _ old <;> try rfl
      · simp [next,AKEPublicClassifier.parse,unary,old.corrupt]
      · simpa [next,AKEPublicClassifier.parse,unary] using old.waiting

theorem opened (s : Store) (w : W) (old : Good s) : Good (openSession w s).2 := by
  unfold openSession
  split <;> repeat' split
  all_goals first | exact old | skip
  apply traced s _ _ old <;> try rfl
  · simpa [next,AKEPublicClassifier.parse,unary] using old.corrupt
  · intro k u a hi hw
    simp only [next,AKEPublicClassifier.parse,unary,List.replicate_succ,List.replicate_zero] at *
    by_cases hk : k<s.sessions.length
    · exact old.waiting _ _ _ (by simpa [List.getElem?_append_left hk] using hi) hw
    · rw [List.getElem?_append_right (Nat.le_of_not_gt hk)] at hi
      cases h : k-s.sessions.length <;> simp [h] at hi
      subst u;contradiction

theorem ttpRow (s : Store) (wire result : W) (old : Good s) :
    Good (trace s (encodeTuple [unary 3,wire,result])) := by
  apply traced s _ _ old <;> try rfl
  · simpa [next,AKEPublicClassifier.parse,unary] using old.corrupt
  · simpa [next,AKEPublicClassifier.parse,unary] using old.waiting

theorem consumed (g : Scheme) (s : Store) (i : ℕ) (st : Session) (w peer p q : W) (t : Ticket)
    (z : Event × Store) (hz : z∈(consume g s i st w peer p q t).support) (old : Good s) : Good z.2 := by
  obtain ⟨k,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  cases k with
  | none => exact finish _ _ _ _ false old
  | some k => exact finish _ _ _ _ true old

theorem delivery (g : Scheme) (n : ℕ) (s : Store) (i : ℕ) (st : Session) (w : W) (z : Event × Store)
    (old : Good s) (hz : z∈(deliverTo g n s i st w).support) : Good z.2 := by
  unfold deliverTo at hz
  split at hz
  next => rw [PMF.mem_support_pure_iff] at hz;subst z;exact old
  next =>
    split at hz
    next =>
      split at hz
      next rp peer h =>
        split at hz
        · obtain ⟨rq,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;exact right _ _ _ _ _ _ _ old
        · rw [PMF.mem_support_pure_iff] at hz;subst z;exact finish _ _ _ _ false old
      next => rw [PMF.mem_support_pure_iff] at hz;subst z;exact finish _ _ _ _ false old
    next =>
      obtain ⟨rp,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;exact left _ _ _ _ _ old
  all_goals repeat' split at hz
  all_goals first
    | exact consumed _ _ _ _ _ _ _ _ _ _ hz old
    | rw [PMF.mem_support_pure_iff] at hz;subst z;exact finish _ _ _ _ false old

theorem step (g : Scheme) (n : ℕ) (s : Store) (q : Fin 7 × W) (z : Event × Store)
    (old : Good s) (hz : z∈(AKEOnlineDriver.step g n q s).support) : Good z.2 := by
  let t := {s with ticks:=s.ticks+1}
  have same : Good t := update s t old rfl rfl rfl
  unfold AKEOnlineDriver.step at hz
  split at hz
  · exact enrolled _ _ _ _ same _ hz
  split at hz
  · exact enrolled _ _ _ _ same _ hz
  split at hz
  · rw [PMF.mem_support_pure_iff] at hz;subst z;exact opened _ _ same
  split at hz
  · split at hz
    next idx w h =>
      split at hz
      · dsimp only at hz
        split at hz
        · exact delivery _ _ _ _ _ _ _ same hz
        · rw [PMF.mem_support_pure_iff] at hz;subst z;exact same
      · rw [PMF.mem_support_pure_iff] at hz;subst z;exact same
    next => rw [PMF.mem_support_pure_iff] at hz;subst z;exact same
  · split at hz
    · obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;exact ttpRow _ _ _ same
    · rw [PMF.mem_support_pure_iff] at hz;subst z;exact same

theorem reachable (g : Scheme) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (input : W)
    (z : W × Store × List Record)
    (hz : z∈(A.runWith (deliver (driver g n) pf (uniformWord g.keyLen) static ideal) input ({},[])).support) :
    Good z.2.1 := by
  apply ProbOracleComp.runWith_invariant _ (fun st : Store × List Record => Good st.1) _ _ _ empty z.1 z.2 hz
  intro q st hold a st' hit
  have h : st'.1∈((deliver (driver g n) pf (uniformWord g.keyLen) static ideal q st).map
    (fun x => x.2.1)).support := (PMF.mem_support_map_iff ..).mpr ⟨(a,st'),hit,rfl⟩
  rw [observation] at h
  obtain ⟨x,hx,he⟩ := (PMF.mem_support_map_iff ..).mp h
  exact he ▸ step g n _ _ _ hold hx

end Foundations.AKEOnlineReachableView
