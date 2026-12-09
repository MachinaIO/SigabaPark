import Definitions.Def_Foundations_AKEOneDelivery
import Definitions.Def_Foundations_MACChallengeIDTrace

/-! # Adaptive nonce collisions in the real and effective AKE1 experiments
The monitor observes precisely the first outgoing flights of honest left roles.
Malformed requests, retries, and other roles contribute no nonce draws.
-/
namespace Foundations.AKEOneNonce
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions

structure Draw where
  i : ℕ
  msg : W
  st : Instance

noncomputable def drawing (q : Fin 7 × W) (s : State) : Option Draw := do
  if q.1≠3 then none else
  let args ← decodeArgs 2 q.2
  match args with
  | [idx,msg] =>
    if idx=unary idx.length then
      let st ← s.sessions[idx.length]?
      if st.running && !st.right && st.first.isNone then some ⟨idx.length,msg,st⟩ else none
    else none
  | _ => none

def sent (s : State) (d : Draw) (nonce : W) : Event × State :=
  let f : AKEOnePartner.First := ⟨nonce,d.st.user.cert⟩
  (event (encodeTuple [unary 0,firstWord f]),
    update {s with ticks:=s.ticks+1} d.i {d.st with first:=some f} d.msg (firstWord f) 0)

theorem draw_step (g : Config) (n : ℕ) (q : Fin 7 × W) (s : State) (d : Draw)
    (hd : drawing q s=some d) : step g n q s=(uniformWord n).map (sent s d) := by
  unfold drawing at hd
  by_cases op : q.1=3
  · simp only [op,ne_eq,not_true_eq_false,ite_false] at hd
    cases eq : decodeArgs 2 q.2 with
    | none => simp [eq] at hd
    | some args =>
      cases args with
      | nil => simp [eq] at hd
      | cons idx xs =>
        cases xs with
        | nil => simp [eq] at hd
        | cons msg xs =>
          cases xs with
          | cons a as => simp [eq] at hd
          | nil =>
            by_cases valid : idx=unary idx.length
            · cases get : s.sessions[idx.length]? with
              | none => simp [eq,if_pos valid,get] at hd
              | some st =>
                by_cases ok : st.running=true ∧ st.right=false ∧ st.first=none
                · obtain ⟨live,role,first⟩ := ok
                  simp [eq,if_pos valid,get,live,role,first] at hd
                  subst d
                  simp [step,op,eq,if_pos valid,get]
                  exact AKEOneDelivery.begin_left g n
                    {s with ticks:=s.ticks+1} idx.length st msg live role first
                · simp [eq,if_pos valid,get,and_assoc,ok] at hd
            · simp [eq,if_neg valid] at hd
  · simp [op] at hd

abbrev Base := State × List Record
structure Monitor where
  base : Base
  seen : Finset W := ∅
  bad : Bool := false

noncomputable def record (m : Monitor) (d : Draw) (k : W) : W × Monitor :=
  let r := sent m.base.1 d k
  (r.1.output,⟨(r.2,m.base.2),insert k m.seen,m.bad || decide (k∈m.seen)⟩)

noncomputable def handler (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (m : Monitor) : PMF (W × Monitor) :=
  match drawing q m.base.1 with
  | none => (deliver (driver g n) pf (uniformWord g.keyLen) static ideal q m.base).map fun r => (r.1,{m with base:=r.2})
  | some d => (uniformWord n).map (record m d)

theorem project (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool) (q : Fin 7 × W) (m : Monitor) :
    deliver (driver g n) pf (uniformWord g.keyLen) static ideal q m.base =
      (handler g n pf ideal q m).map (fun x => (x.1,x.2.base)) := by
  unfold handler
  cases eq : drawing q m.base.1 with
  | none => rw [PMF.map_comp];exact (PMF.map_id _).symm
  | some d =>
    unfold deliver
    change ((step g n q m.base.1).bind _)=_
    rw [draw_step g n q m.base.1 d eq,PMF.bind_map,PMF.map_comp,← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro k _;rfl

private theorem hazard (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool) (q : Fin 7 × W) (m : Monitor)
    (clean : ¬m.bad=true) :
    (handler g n pf ideal q m).toOuterMeasure {x | x.2.bad=true}≤m.seen.card*((1:ENNReal)/2^n) := by
  cases h : drawing q m.base.1 with
  | none => simp [handler,h,PMF.toOuterMeasure_map_apply,Set.preimage,clean]
  | some d =>
    simpa [handler,h,PMF.toOuterMeasure_map_apply,Set.preimage,record,clean] using
      BitString.toOuterMeasure_uniformList_finset_le n m.seen

theorem nonce_bound (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (input : W) (s : State) :
    let m : Monitor := {base:=(s,[])}
    (A.runWith (handler g n pf ideal) input m).toOuterMeasure {r | r.2.bad=true} ≤
      (A.time.choose 2 : ℕ)*((1:ENNReal)/2^n) := by
  intro m
  have grow (q : Fin 7 × W) (z : Monitor) (x : W × Monitor)
      (hx : x∈(handler g n pf ideal q z).support) : x.2.seen.card≤z.seen.card+1 := by
    cases h : drawing q z.base.1 with
    | none =>
      simp only [handler,h,PMF.mem_support_map_iff] at hx
      obtain ⟨v,_,rfl⟩ := hx
      exact Nat.le_succ _
    | some d =>
      simp only [handler,h,PMF.mem_support_map_iff] at hx
      obtain ⟨v,_,rfl⟩ := hx
      exact Finset.card_insert_le ..
  have h := ProbOracleComp.toOuterMeasure_bad_choose_two_le (handler:=handler g n pf ideal) (bad:=fun r => r.bad=true)
    (fun r => r.seen.card) ((1:ENNReal)/2^n) (hazard g n pf ideal) (fun q z _ x hx _ => grow q z x hx)
    (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time input).1 (s:=m) (by simp [m])
  simpa [Machine.runWith,m] using h

theorem erase (g : Config) (n : ℕ) (pf : Partner) (ideal : Bool) (A : Machine 7) (input : W) (s : State) :
    A.runWith (deliver (driver g n) pf (uniformWord g.keyLen) static ideal) input (s,[]) =
      (A.runWith (handler g n pf ideal) input ({base:=(s,[])} : Monitor)).map (fun x => (x.1,x.2.base)) := by
  exact Relay.runWith_stateMap _ _ Monitor.base (project g n pf ideal) (A.machine.runOracle A.time input) ({base:=(s,[])} : Monitor)

end Foundations.AKEOneNonce
