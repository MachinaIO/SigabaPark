import Definitions.Def_Foundations_AKEOnlineMissRead

/-! Adaptive composition of the actual MAC verification experiment across
ticket misses. On a miss outside the primitive message domain the simulation
retains the genuine read and records a separate exceptional event. -/
namespace Foundations.AKEOnlineForgeryMonitor
open SigabaNeo Cslib AKEPartner AKEOnlineTickets AKEExperiment AKETicketMiss AKEJournalHost
open AKEOnlineTicketForgery AKEOnlineMissRead

structure State (g : Scheme) where
  base : AKETicketGuard.Full g
  missed : Bool := false
  accepted : Bool := false
  outside : Bool := false

def project {g : Scheme} (s : State g) := (s.base,s.missed)

noncomputable def readAt (g : Scheme) (s : State g) (a : Attempt) : PMF (Option W × Bool × Bool) :=
  if MAC.IsMsg g.mac (pair a).1 then
    (probe g a (history a.st.longTerm s.base.1.2.val) s.accepted).map fun z => (z.1,z.2.2,s.outside)
  else (AKEOnlineTickets.read g a.st.longTerm a.peer a.p a.q a.ticket).map fun k =>
    (k,s.accepted,s.outside || k.isSome)

theorem readLaw (g : Scheme) (n : ℕ) (q : Fin 7 × W) (s : State g) (a : Attempt)
    (miss : missing n q s.base.1=some a) :
    (readAt g s a).map Prod.fst=AKEOnlineTickets.read g a.st.longTerm a.peer a.p a.q a.ticket := by
  unfold readAt
  split
  next ok =>
    rw [PMF.map_comp]
    exact (verification n q s.base.1 a miss _ (fun _ => Iff.rfl) ok s.accepted).1
  next =>
    rw [PMF.map_comp];exact PMF.map_id _

noncomputable def call (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : State g) : PMF (W × State g) :=
  match missing n q s.base.1 with
  | none =>
    (deliver (AKEJournalHost.driver g T n C) pf (uniformWord g.keyLen) static ideal q s.base).map fun z =>
      (z.1,{s with base:=z.2})
  | some a => (readAt g s a).bind fun r =>
    (AKETicketGuard.finish g T n C pf ideal q s.base (delivered s.base.1 a r.1)).map fun z =>
      (z.1,⟨z.2,s.missed || r.1.isSome,r.2.1,r.2.2⟩)

theorem step (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : State g) :
    ((call g T n C pf ideal q s).map (fun z => (z.1,project z.2)))=
      OracleComp.withBadFlag (AKETicketGuard.call g T n C pf ideal false) q (project s) := by
  cases hm : missing n q s.base.1 with
  | none =>
    simp only [call,hm,OracleComp.withBadFlag,project,AKETicketGuard.call,PMF.map_bind,PMF.map_comp,Function.comp_def]
    rw [←AKETicketGuard.route,PMF.map_bind]
    simp [Prod.map]
  | some a =>
    simp only [call,hm,OracleComp.withBadFlag,project,AKETicketGuard.call,PMF.map_bind,PMF.map_comp,
      Function.comp_def,Bool.false_and,Bool.false_eq_true,ite_false]
    rw [call_read g T n C q s.base.1 a hm,←readLaw g n q s a hm]
    simp only [PMF.bind_map,PMF.map_comp,Function.comp_def,finished]
    rfl

def Valid {g : Scheme} (s : State g) := s.missed=true → s.accepted=true ∨ s.outside=true

private theorem probe_mono (g : Scheme) (a : Attempt) (H : History) (r : Option W × History × Bool)
    (hr : r∈(probe g a H true).support) : r.2.2=true := by
  obtain ⟨z,hz,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
  have won : z.2.2=true := by
    simp only [MAC.vqOracle,MAC.verifyOp,MAC.signOp,show (1:Fin 2)≠0 by decide,ite_false] at hz
    repeat' split at hz
    all_goals first
      | obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;rfl
      | rw [PMF.mem_support_pure_iff] at hz;subst z;rfl
  split at hr
  · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact won
  · rw [PMF.mem_support_pure_iff] at hr;subst r;exact won

theorem invariant (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : State g) (hs : Valid s) (z : W × State g) (hz : z∈(call g T n C pf ideal q s).support) :
    Valid z.2 := by
  cases miss : missing n q s.base.1 with
  | none =>
    simp only [call,miss,PMF.mem_support_map_iff] at hz
    obtain ⟨_,_,rfl⟩ := hz;exact hs
  | some a =>
    simp only [call,miss,PMF.mem_support_bind_iff] at hz
    obtain ⟨r,hr,hz⟩ := hz
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    unfold readAt at hr
    split at hr
    next ok =>
      obtain ⟨o,ho,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      change (s.missed || o.1.isSome)=true → o.2.2=true ∨ s.outside=true
      rw [Bool.or_eq_true]
      rintro (old|newHit)
      · rcases hs old with old|old
        · left;rw [old] at ho;exact probe_mono g a _ o ho
        · exact Or.inr old
      · exact Or.inl ((verification n q s.base.1 a miss _ (fun _ => Iff.rfl) ok s.accepted).2 o ho newHit)
    next =>
      obtain ⟨k,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      change (s.missed || k.isSome)=true → s.accepted=true ∨ (s.outside || k.isSome)=true
      simp only [Bool.or_eq_true]
      grind [Valid]

noncomputable def experiment (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n)
    (pf : Partner) (ideal : Bool) (params : W) :=
  A.runWith (call g A.time n C pf ideal) (encodeTuple [params,[]]) {base:=(({},empty g),[])}

theorem extract (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n) (pf : Partner)
    (ideal : Bool) (params : W) :
    (AKETicketGuard.monitor g n A C pf ideal false params).toOuterMeasure {r | r.2.2=true} ≤
      (experiment g n A C pf ideal params).toOuterMeasure {r | r.2.accepted=true}+
      (experiment g n A C pf ideal params).toOuterMeasure {r | r.2.outside=true} := by
  let init : State g := {base:=(({},empty g),[])}
  let w := encodeTuple [params,[]]
  let H := call g A.time n C pf ideal
  let O := OracleComp.withBadFlag (AKETicketGuard.call g A.time n C pf ideal false)
  have projectLaw := Relay.runWith_stateMap H O project (fun q s => (step g A.time n C pf ideal q s).symm)
    (A.machine.runOracle A.time w) init
  change A.runWith O w (project init)=(A.runWith H w init).map (fun z => (z.1,project z.2)) at projectLaw
  change (A.runWith O w (project init)).toOuterMeasure _ ≤ _
  rw [projectLaw,PMF.toOuterMeasure_map_apply]
  apply le_trans _ (MeasureTheory.measure_union_le (μ:=(experiment g n A C pf ideal params).toOuterMeasure) _ _)
  apply PMF.toOuterMeasure_mono
  rintro ⟨v,s⟩ ⟨hit,reachable⟩
  have inv := ProbOracleComp.runWith_invariant H Valid
    (fun q st h v t hr => invariant g _ n C pf ideal q st h (v,t) hr)
    (A.machine.runOracle A.time w) init (by simp [Valid,init]) v s reachable
  exact inv hit

end Foundations.AKEOnlineForgeryMonitor
