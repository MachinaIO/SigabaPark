import Definitions.Def_Foundations_AKEOnlinePresampledClient

/-! In the real presampled seven-channel run, the unique selected
registration holds the challenge key, even after arbitrary subsequent
corrupt registrations. Interior slots do not need a bound on later calls. -/
namespace Foundations.AKEOnlineChallengeSlot
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver
open AKEOnlineAdaptiveEnrollment AKEOnlineRecipientEnrollment AKEOnlinePortHybrid AKETicketUserHybrid
open AKEOnlineCredentialBirthday hiding store
open AKEOnlineCipherHybrid AKEOnlineBlindDelivery

def Valid (T j : ℕ) (k : W) (s : Base × Option W) := At T j s.1.1.1 ⟨k,[]⟩ ∧
  (match s.2 with | some e => e=k ∧ s.1.1.1.honest.length≤j | none => j<s.1.1.1.honest.length)

private theorem stableAt (T j : ℕ) (k : W) (s t : Store) (hs : s.registry=t.registry)
    (hh : s.honest=t.honest) (ok : At T j s ⟨k,[]⟩) : At T j t ⟨k,[]⟩ := by
  intro id u reg h ix
  exact ok id u (hs ▸ reg) (hh ▸ h) (by simpa [slot,hh] using ix)

private theorem inserted (T j : ℕ) (jT : j<T) (k : W) (s : Store) (id : W) (u : Keys)
    (c : Bool) (old : At T j s ⟨k,[]⟩) (fresh : id∉s.honest)
    (matchKey : c=false → s.honest.length=j → u.enc=k) :
    At T j (AKEOnlineBlindEnrollment.insert s c id u).2 ⟨k,[]⟩ := by
  intro name key lookup honest ix
  cases c
  · change name∈id::s.honest at honest
    change List.lookup name ((id,u)::s.registry)=some key at lookup
    by_cases eq : name=id
    · subst name
      simp at lookup
      subst key
      have bound : min T s.honest.length=j := by
        simpa [slot,AKEOnlineBlindEnrollment.insert,List.idxOf_append,List.mem_reverse,fresh] using ix
      exact matchKey rfl (by omega)
    · have mem : name∈s.honest := (List.mem_cons.mp honest).resolve_left eq
      apply old name key (by simpa [List.lookup,beq_eq_false_iff_ne.mpr eq] using lookup) mem
      simpa [slot,AKEOnlineBlindEnrollment.insert,List.idxOf_append,List.mem_reverse.mpr mem] using ix
  · change name∈s.honest at honest
    have ne : name≠id := fun eq => fresh (eq ▸ honest)
    exact old name key (by simpa [AKEOnlineBlindEnrollment.insert,trace,List.lookup,beq_eq_false_iff_ne.mpr ne] using lookup) honest ix

private theorem unchanged (g : Scheme) (T n stage : ℕ) (pf : Partner) (ideal : Bool)
    (q : Fin 7 × W) (s : Base) (no : ¬enrolled q) (z : W × Base) (hz : z∈(original g T n stage pf ideal q s).support) :
    z.2.1.1.honest=s.1.1.honest := by
  have obs : z.2.1∈((deliver (AKETicketUserHybrid.driver g T n stage) pf (uniformWord g.keyLen) static ideal q s).map
    (fun x => x.2.1)).support := (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩
  rw [observation] at obs
  obtain ⟨r,hr,eq⟩ := (PMF.mem_support_map_iff ..).mp obs
  rw [←eq]
  by_cases issue : q.1=4
  · simp only [AKETicketUserHybrid.driver,issue,ite_true,issuer] at hr
    obtain ⟨⟨w,b⟩,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr;rfl
  · simp only [AKETicketUserHybrid.driver,issue,ite_false] at hr
    by_cases send : q.1=3
    · obtain ⟨op,w⟩ := q;dsimp at send;subst op
      rw [AKEOnlineBlindDelivery.port] at hr
      obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact AKEOnlineCPAClient.honest_route w n (tick s.1.1) _ x hx
    have c0 : q.1≠0 := fun h => no (Or.inl h)
    have c1 : q.1≠1 := fun h => no (Or.inr h)
    have miss : missed n q s.1=none := by simp [missed,AKETicketMiss.seen,send]
    simp only [machine,miss,raw,issue,send,ite_false] at hr
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    simp only [AKEOnlineDriver.step,c0,c1,send,issue,ite_false] at hx
    split at hx <;> rw [PMF.mem_support_pure_iff] at hx <;> subst x
    · exact AKEOnlineCPAClient.honest_open q.2 (tick s.1.1)
    · rfl

theorem preserve (g : Scheme) (T n stage j : ℕ) (jT : j<T) (pf : Partner) (ideal : Bool) (k : W)
    (q : Fin 7 × W) (s : Base × Option W) (old : Valid T j k s) (r : W × (Base × Option W))
    (hr : r∈(host g T n stage j pf ideal false q s).support) : Valid T j k r.2 := by
  have process (x : W × Base) (off : active j q s.1=false)
      (hx : x∈(original g T n stage pf ideal q s.1).support) : Valid T j k (x.2,s.2) := by
    by_cases reg : enrolled q
    · rw [actual _ _ _ _ _ _ _ _ reg] at hx
      obtain ⟨e,_,h⟩ := (PMF.mem_support_bind_iff ..).mp hx
      obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
      let c := decide (q.1=1)
      let t := tick s.1.1.1
      by_cases acc : accepts t c q.2=true
      · have fresh : q.2∉s.1.1.1.honest := by simpa [accepts,t,tick] using (show ¬q.2∈t.honest from by
            intro h;simp [accepts,h] at acc)
        have either : c=true ∨ s.1.1.1.honest.length≠j := by
          by_contra hn
          have isFalse : c=false := by cases h : c <;> tauto
          have index : s.1.1.1.honest.length=j := by tauto
          have op : q.1=0 := reg.resolve_right (by simpa [c] using isFalse)
          have accepted : accepts s.1.1.1 false q.2=true := by simpa [isFalse,t,tick,accepts] using acc
          simp [active,op,use,accepted,index] at off
        have key := inserted T j jT k t q.2 ⟨e,a⟩ c old.1 fresh
          (fun cf ix => False.elim (either.elim (fun h => by simp [cf] at h) (fun h => h ix)))
        change Valid T j k ((AKEOnlineCredentialBirthday.store s.1 q.2 ⟨e,a⟩ c).2,s.2)
        have limit := old.2
        cases hc : c <;> cases hold : s.2 <;>
          simp [Valid,AKEOnlineCredentialBirthday.store,t,tick,hc,hold,accepts] at limit ⊢ <;>
          simp [t,tick,hc,accepts] at acc <;> simp [hc] at either key <;>
          simp_all [AKEOnlineBlindEnrollment.insert,t,tick,trace] <;> omega
      · change Valid T j k ((AKEOnlineCredentialBirthday.store s.1 q.2 ⟨e,a⟩ c).2,s.2)
        unfold AKEOnlineCredentialBirthday.store
        dsimp only [t,tick] at acc
        rw [if_neg acc]
        exact ⟨old.1,old.2⟩
    · have h := unchanged _ _ _ _ _ _ _ _ reg _ hx
      have rr := AKEOnlineRosterInvariant.unchanged _ _ _ _ _ _ _ _ reg _ hx
      exact ⟨stableAt _ _ _ _ _ rr.symm h.symm old.1,by simpa only [h] using old.2⟩
  cases hold : s.2 with
  | none =>
    have off : active j q s.1=false := by
      have lim := old.2;simp [hold] at lim
      simp [active,use,show s.1.1.1.honest.length≠j by omega]
    simp only [host,hold] at hr
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    simpa [hold] using process x off hx
  | some e =>
    by_cases on : active j q s.1=true
    · simp [host,hold,on,AKEOnlineAdaptiveEnrollment.selected] at hr
      obtain ⟨a,_,rfl⟩ := hr
      have lim := old.2
      simp [hold] at lim
      obtain ⟨eq,reg,len⟩ : e=k ∧ accepts s.1.1.1 false q.2=true ∧ s.1.1.1.honest.length=j := by
        simp [active,use] at on;tauto
      have fresh : q.2∉s.1.1.1.honest := by intro h;simp [accepts,h] at reg
      exact ⟨inserted T j jT k (tick s.1.1.1) q.2 ⟨e,a⟩ false old.1 fresh (by simp [eq]),
        by change j < (q.2::s.1.1.1.honest).length;simp [len]⟩
    · simp only [host,hold,if_neg on] at hr
      obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      simpa [hold] using process x (by simpa using on) hx

end Foundations.AKEOnlineChallengeSlot
