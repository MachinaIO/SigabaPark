import Definitions.Def_Foundations_AKEOnlineDriver
import Definitions.Def_Foundations_AKEOneNonce

/-! # Nonce repetitions in the complete adaptive OnlineTTP experiment
Each honest initiator start and each responder's first well-formed incoming
flight contributes exactly one fresh nonce. TTP requests, retries, and
aborted or completed sessions contribute none. The birthday bound applies
jointly across the two roles in both key experiments.
-/
namespace Foundations.AKEOnlineNonce
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEWireCheck

structure Draw where
  index : ℕ
  session : Session
  input : W
  peer : Option (W × W)

def choice (n i : ℕ) (st : Session) (msg : W) : Option Draw :=
  match st.phase with
  | .beginSession =>
    if st.right then
      match fields 2 msg with
      | some [rP,p] => if rP.length=n then some ⟨i,st,msg,some (rP,p)⟩ else none
      | _ => none
    else some ⟨i,st,msg,none⟩
  | _ => none

def drawing (n : ℕ) (q : Fin 7 × W) (s : Store) : Option Draw := do
  if q.1≠3 then none else
  match ←fields 2 q.2 with
  | [idx,msg] => if idx≠unary idx.length then none else choice n idx.length (←s.sessions[idx.length]?) msg
  | _ => none

def sent (s : Store) (d : Draw) (nonce : W) :=
  match d.peer with
  | none => running s d.index d.session (.leftWait nonce) d.input (encodeTuple [nonce,d.session.user])
  | some (rP,p) => running s d.index d.session (.rightWait p rP nonce) d.input (request p d.session.user rP nonce)

theorem local_draw (g : Scheme) (n i : ℕ) (s : Store) (st : Session) (msg : W) (d : Draw)
    (hit : choice n i st msg=some d) :
    deliverTo g n s i st msg=(uniformWord n).map (sent s d) := by
  unfold choice at hit
  split at hit
  next phase =>
    split at hit
    next role =>
      split at hit
      next rP p packet =>
        split at hit
        next len => cases hit;simp [deliverTo,phase,role,packet,len];rfl
        next => contradiction
      next => contradiction
    next role => cases hit;simp [deliverTo,phase,role];rfl
  next => contradiction

theorem draw_step (g : Scheme) (n : ℕ) (q : Fin 7 × W) (s : Store) (d : Draw) (hit : drawing n q s=some d) :
    step g n q s=(uniformWord n).map (sent {s with ticks:=s.ticks+1} d) := by
  unfold drawing at hit
  by_cases op : q.1=3
  · simp only [op,ne_eq,not_true_eq_false,ite_false] at hit
    cases f : fields 2 q.2 with
    | none => simp [f] at hit
    | some xs =>
      simp only [f,bind,Option.bind] at hit
      split at hit
      next idx msg =>
        split at hit
        next => contradiction
        next ok =>
          have valid : idx=unary idx.length := by simpa using ok
          cases found : s.sessions[idx.length]? with
          | none => simp [found] at hit
          | some st =>
            simp only [found,Option.bind] at hit
            simp [step,op,f,if_pos valid,found]
            exact local_draw _ _ _ _ _ _ _ hit
      next => contradiction
  · simp [op] at hit

abbrev Base := Store × List Record
structure Monitor where
  base : Base
  seen : Finset W := ∅
  bad : Bool := false

def record (s : Monitor) (d : Draw) (k : W) : W × Monitor :=
  let r := sent {s.base.1 with ticks:=s.base.1.ticks+1} d k
  (r.1.output,⟨(r.2,s.base.2),insert k s.seen,s.bad || decide (k∈s.seen)⟩)

noncomputable def handler (g : Scheme) (n : ℕ) (pf : Partner) (ideal : Bool) (q : Fin 7 × W) (s : Monitor) :=
  match drawing n q s.base.1 with
  | none => (deliver (driver g n) pf (uniformWord g.keyLen) static ideal q s.base).map (fun (z : W × Base) => (z.1,{s with base:=z.2}))
  | some d => (uniformWord n).map (record s d)

theorem project (g : Scheme) (n : ℕ) (pf : Partner) (ideal : Bool) (q : Fin 7 × W) (s : Monitor) :
    deliver (driver g n) pf (uniformWord g.keyLen) static ideal q s.base=
      (handler g n pf ideal q s).map (fun r => (r.1,r.2.base)) := by
  cases h : drawing n q s.base.1 with
  | none => simp only [handler,h,PMF.map_comp];exact (PMF.map_id _).symm
  | some d =>
    unfold deliver
    change ((step g n q s.base.1).bind _)=_
    rw [draw_step g n q s.base.1 d h,PMF.bind_map]
    rw [handler,h,PMF.map_comp,←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro k _
    cases p : d.peer <;> simp [record,sent,p,running,event,Function.comp_def]

theorem erase (g : Scheme) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (input : W) (s : Store) :
    A.runWith (deliver (driver g n) pf (uniformWord g.keyLen) static ideal) input (s,[])=
      (A.runWith (handler g n pf ideal) input ({base:=(s,[])} : Monitor)).map (fun r => (r.1,r.2.base)) :=
  Relay.runWith_stateMap _ _ Monitor.base (project g n pf ideal) (A.machine.runOracle A.time input) ({base:=(s,[])} : Monitor)

theorem collision (g : Scheme) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (input : W) (s : Store) :
    (A.runWith (handler g n pf ideal) input ({base:=(s,[])} : Monitor)).toOuterMeasure {r | r.2.bad=true} ≤
      (A.time.choose 2 : ℕ)*((1:ENNReal)/2^n) := by
  let m : Monitor := {base:=(s,[])}
  suffices result : (A.runWith (handler g n pf ideal) input m).toOuterMeasure {r | r.2.bad=true} ≤
      ((A.time*m.seen.card+A.time.choose 2 : ℕ):ENNReal)*((1:ENNReal)/2^n) by simpa [m] using result
  apply ProbOracleComp.toOuterMeasure_bad_choose_two_le (handler:=handler g n pf ideal) (bad:=fun m => m.bad=true)
    (fun m => m.seen.card) ((1:ENNReal)/2^n) _ _ (A.machine.query_bounds_runOracle A.time input).1 (s:=m) (by simp [m])
  · intro q m clean
    cases eq : drawing n q m.base.1 with
    | none => simp [handler,eq,PMF.toOuterMeasure_map_apply,Set.preimage,clean]
    | some d => simpa [handler,eq,record,PMF.toOuterMeasure_map_apply,Set.preimage,clean] using
        BitString.toOuterMeasure_uniformList_finset_le n m.seen
  · intro q m _ r hr _
    cases eq : drawing n q m.base.1 with
    | none =>
      simp only [handler,eq,PMF.mem_support_map_iff] at hr
      obtain ⟨_,_,rfl⟩ := hr
      exact Nat.le_succ _
    | some d =>
      simp only [handler,eq,PMF.mem_support_map_iff] at hr
      obtain ⟨_,_,rfl⟩ := hr
      exact Finset.card_insert_le ..

end Foundations.AKEOnlineNonce
