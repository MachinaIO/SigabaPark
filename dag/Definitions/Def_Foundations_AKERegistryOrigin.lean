import Definitions.Def_Foundations_AKECAInteraction

/-! # Origin of certificate payloads in the adaptive AKE1 signing journal
For each issued payload the identity is corrupt, or an honest registry entry
contains that exact certified public key tuple. The registry maintains unique
honest identities disjoint from corrupt identities. These properties hold
even when a corrupt registration supplies arbitrary verification keys.
-/
namespace Foundations.AKERegistryOrigin
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKECAOracle AKECAInteraction

def At (s : State) (u : Public) := u.id∈s.corrupt ∨ ∃ user∈s.users,user.cert.owner=u
structure Sound (h : Host) : Prop where
  origin : ∀ u, payload u∈h.2.map Prod.fst → At h.1 u
  unique : (ids h.1).Nodup
  separate : ∀ id∈ids h.1,id∉h.1.corrupt

theorem payload_injective : Function.Injective payload := by
  rintro ⟨i,e,v⟩ ⟨i',e',v'⟩ h
  have eq := encodeTuple_injective h
  simpa [payload] using eq

private theorem ordinary (g : Config) (n : ℕ) (q : Fin 7 × W) (s : State)
    (a : q.1≠0) (b : q.1≠1) (r : Event × State) (hr : r∈(step g n q s).support) :
    r.2.users=s.users ∧ r.2.corrupt=s.corrupt := by
  simp only [step,if_neg a,if_neg b] at hr
  repeat' first | split at hr | unfold openSession at hr | unfold deliverTo at hr |
    (obtain ⟨x,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr) |
    (obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr;exact ⟨rfl,rfl⟩) |
    (simp only [rejected,stop,PMF.mem_support_pure_iff] at hr;subst r;exact ⟨rfl,rfl⟩)

  all_goals change r∈(PMF.pure _).support at hr;rw [PMF.mem_support_pure_iff] at hr;subst r;exact ⟨rfl,rfl⟩

private theorem issued (g : Config) (ask : W) (u : Public) (log : Journal) (r : Cert × Journal)
    (hr : r∈(issueAt (Signature.signOracle g.a g.CA none ask) u log).support) :
    r.1.owner=u ∧ (∀ v, payload v∈r.2.map Prod.fst → payload v∈log.map Prod.fst ∨ v=u) := by
  unfold issueAt Signature.signOracle at hr
  split at hr
  · simp only [PMF.mem_support_map_iff] at hr
    obtain ⟨_,⟨sig,_,rfl⟩,rfl⟩ := hr
    exact ⟨rfl,by intro v h;simpa [payload_injective.eq_iff] using h⟩
  · simp only [PMF.pure_map,PMF.mem_support_pure_iff] at hr
    subst r
    exact ⟨rfl,fun _ h => Or.inl h⟩

private theorem transport {s t : State} {j : Journal} (h : Sound (s,j))
    (us : t.users=s.users) (co : t.corrupt=s.corrupt) : Sound (t,j) := by
  obtain ⟨orig,nd,dis⟩ := h
  exact ⟨by simpa [At,us,co] using orig,by simpa [ids,us] using nd,by simpa [ids,us,co] using dis⟩

theorem step_sound (g : Config) (n : ℕ) (pk ask : W) (q : Fin 7 × W) (h : Host) (prior : Sound h)
    (r : Event × Host) (hr : r∈((external g n pk (Signature.signOracle g.a g.CA none ask)).step q h).support) :
    Sound r.2 := by
  by_cases a : q.1=0
  · simp only [external,if_pos a,reg] at hr
    split at hr
    · simp only [PMF.mem_support_pure_iff] at hr;subst r;exact transport prior rfl rfl
    next unknown =>
      obtain ⟨ek,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
      obtain ⟨vk,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
      obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      obtain ⟨owner,hist⟩ := issued g ask _ _ c hc
      constructor
      · intro u hu
        rcases hist u hu with old|rfl
        · rcases prior.origin u old with corrupt|⟨user,hu,eq⟩
          · exact Or.inl corrupt
          · exact Or.inr ⟨user,List.mem_cons_of_mem _ hu,eq⟩
        · exact Or.inr ⟨_,List.mem_cons_self,owner⟩
      · simpa [ids,owner,hide] using List.nodup_cons.mpr ⟨fun hi => unknown (Or.inl hi),prior.unique⟩
      · intro id hi
        simp [ids,owner,hide] at hi
        rcases hi with rfl|hi
        · exact fun hc => unknown (Or.inr hc)
        · apply prior.separate id;simpa [ids] using hi
  · by_cases b : q.1=1
    · simp only [external,if_neg a,if_pos b,corruptAt] at hr
      split at hr
      next id ek vk eq =>
        split at hr
        · simp only [PMF.mem_support_pure_iff] at hr;subst r;exact transport prior rfl rfl
        next unknown =>
          obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
          obtain ⟨_,hist⟩ := issued g ask _ _ c hc
          constructor
          · intro u hu
            rcases hist u hu with old|rfl
            · rcases prior.origin u old with corrupt|honest
              · exact Or.inl (List.mem_cons_of_mem _ corrupt)
              · exact Or.inr honest
            · exact Or.inl List.mem_cons_self
          · exact prior.unique
          · intro x hx
            exact List.not_mem_cons_of_ne_of_not_mem (fun eq => unknown (eq ▸ hx)) (prior.separate x hx)
      next => simp only [PMF.mem_support_pure_iff] at hr;subst r;exact transport prior rfl rfl
    · simp only [external,if_neg a,if_neg b,PMF.mem_support_map_iff] at hr
      obtain ⟨v,hv,rfl⟩ := hr
      obtain ⟨hu,hc⟩ := ordinary _ _ _ _ a b _ hv
      exact transport prior hu hc

end Foundations.AKERegistryOrigin
