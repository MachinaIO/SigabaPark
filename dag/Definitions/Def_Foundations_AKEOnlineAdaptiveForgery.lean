import Definitions.Def_Foundations_AKEOnlineSessionDomain

/-! Extraction on the complete seven-channel protocol: a completed fresh
delivery implies acceptance by the MAC verification oracle for the delivering recipient. The domain
exception is unreachable under the book's clock-dependent domain envelope. -/
namespace Foundations.AKEOnlineAdaptiveForgery
open SigabaNeo Cslib AKEPartner AKEOnlineTickets AKEExperiment AKETicketMiss
open AKEJournalHost AKEOnlineForgeryMonitor AKEOnlineTicketForgery AKEOnlineSessionDomain

private theorem projects (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : State g) (z : W × State g) (hz : z∈(call g T n C pf ideal q s).support) :
    ∃ ev, (ev,z.2.base.1.1)∈(AKEOnlineDriver.step g n q s.base.1.1).support := by
  have h : (z.1,AKEOnlineForgeryMonitor.project z.2)∈((call g T n C pf ideal q s).map (fun x => (x.1,AKEOnlineForgeryMonitor.project x.2))).support := (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩
  rw [AKEOnlineForgeryMonitor.step] at h
  change _ ∈ ((AKETicketGuard.call g T n C pf ideal false q s.base).map _).support at h
  obtain ⟨r,hr,eq⟩ := (PMF.mem_support_map_iff ..).mp h
  have e : r.2.1=z.2.base := congrArg (fun t : W × AKETicketGuard.Full g × Bool => t.2.1) eq
  have erase : (r.1,r.2.1)∈(deliver (driver g T n C) pf (uniformWord g.keyLen) static ideal q s.base).support := by
    rw [←AKETicketGuard.erase];exact (PMF.mem_support_map_iff ..).mpr ⟨r,hr,rfl⟩
  have state : z.2.base.1∈(((driver g T n C).step q s.base.1).map Prod.snd).support := by
    rw [←observation _ pf (uniformWord g.keyLen) static ideal q s.base.1 s.base.2]
    exact (PMF.mem_support_map_iff ..).mpr ⟨(r.1,r.2.1),erase,congrArg Prod.fst e⟩
  obtain ⟨v,hv,ev⟩ := (PMF.mem_support_map_iff ..).mp state
  refine ⟨v.1,?_⟩
  rw [←AKEJournalHost.project g T n C q s.base.1]
  exact (PMF.mem_support_map_iff ..).mpr ⟨v,hv,Prod.ext rfl (congrArg Prod.fst ev)⟩

private theorem admissible (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : State g) (old : Good T n s.base.1.1 ∧ s.outside=false)
    (width : q.2.length≤T) (z : W × State g) (hz : z∈(call g T n C pf ideal q s).support) :
    Good T n z.2.base.1.1 ∧ z.2.outside=false := by
  obtain ⟨ev,hr⟩ := projects g T n C pf ideal q s z hz
  refine ⟨AKEOnlineSessionDomain.step g T n s.base.1.1 q (ev,z.2.base.1.1) old.1 width hr,?_⟩
  clear hr ev
  cases miss : missing n q s.base.1 with
  | none =>
    simp only [call,miss,PMF.mem_support_map_iff] at hz
    obtain ⟨_,_,rfl⟩ := hz;exact old.2
  | some a =>
    have ok := AKEOnlineSessionDomain.message g T n s.base.1 q a C.domain old.1 width miss
    simp only [call,miss,PMF.mem_support_bind_iff] at hz
    obtain ⟨r,hr,hz⟩ := hz
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    simp only [readAt,ok,ite_true,PMF.mem_support_map_iff] at hr
    obtain ⟨_,_,rfl⟩ := hr
    exact old.2

theorem accepts (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n) (pf : Partner)
    (ideal : Bool) (params : W) :
    prob (AKETicketGuard.monitor g n A C pf ideal false params) (fun r => r.2.2=true) ≤
      prob (AKEOnlineForgeryMonitor.experiment g n A C pf ideal params) (fun r => r.2.accepted=true) := by
  let m : State g := {base:=(({},empty g),[])}
  let w := encodeTuple [params,[]]
  let H := call g A.time n C pf ideal
  let safe := fun q s => if q.2.length≤A.time then H q s else PMF.pure ([],s)
  have clamp := FDHNativeRelay.agree_calls A w H safe (fun q h => funext fun s => by simp [safe,h]) m
  have no : (AKEOnlineForgeryMonitor.experiment g n A C pf ideal params).toOuterMeasure {r | r.2.outside=true}=0 := by
    apply (PMF.toOuterMeasure_apply_eq_zero_iff ..).2
    rw [Set.disjoint_left]
    rintro ⟨v,st⟩ hv yes
    change (v,st)∈(A.runWith H w m).support at hv
    rw [clamp] at hv
    let I := fun s : State g => Good A.time n s.base.1.1 ∧ s.outside=false
    have inv := ProbOracleComp.runWith_invariant safe I (fun q s hs v st hr => by
      by_cases h : q.2.length≤A.time
      · simp only [safe,h,ite_true] at hr
        exact admissible g _ n C pf ideal q s hs h (v,st) hr
      · simp [safe,h] at hr;exact hr.2.symm ▸ hs)
      (A.machine.runOracle A.time w) m (by simp [m,Good,I]) v st hv
    change st.outside=true at yes
    simp [inv.2] at yes
  have h := extract g n A C pf ideal params
  rw [no,add_zero] at h
  exact ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _) h

end Foundations.AKEOnlineAdaptiveForgery
