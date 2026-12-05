import Definitions.Def_Foundations_AKERegistryGame
import Definitions.Def_Foundations_AKEFinishedCertificate

/-! # Honest peer credentials in AKE1 completions outside the CA event
On either role a finishing query carries the certificate naming the reported
peer. If its identity belongs to an honest registered user, the certificate
contains that user's registered public keys except when the current query is
detected as an ordinary EUF-CMA candidate. Its stamp need not match the
original stamp on the same payload.
-/
namespace Foundations.AKECompletionOrigin
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKEIncomingCertificates
open AKEClockDomains AKECertificateStop AKERegistryOrigin AKERegistryGame

private theorem response_peer (g : Config) (pk sk nonce : W) (us them : Cert) (x : Reply) (p k : W)
    (ok : some (x,p,k)∈(respond g pk sk nonce us them).support) : p=them.owner.id := by
  obtain ⟨v,_,ho⟩ := (PMF.mem_support_bind_iff ..).mp ok
  split at ho
  · obtain ⟨key,_,ho⟩ := (PMF.mem_support_bind_iff ..).mp ho
    obtain ⟨c,_,ho⟩ := (PMF.mem_support_bind_iff ..).mp ho
    obtain ⟨sig,_,eq⟩ := (PMF.mem_support_map_iff ..).mp ho
    cases eq;rfl
  · simp at ho

private theorem accept_peer (g : Config) (pk sk nonce id : W) (r : Reply) (p k : W)
    (ok : some (p,k)∈(accept g pk sk nonce id r).support) : p=r.cert.owner.id := by
  obtain ⟨v,_,ho⟩ := (PMF.mem_support_bind_iff ..).mp ok
  split at ho
  · obtain ⟨v,_,ho⟩ := (PMF.mem_support_bind_iff ..).mp ho
    split at ho
    · obtain ⟨raw,_,eq⟩ := (PMF.mem_support_map_iff ..).mp ho
      obtain ⟨z,_,eq⟩ := Option.map_eq_some_iff.mp eq
      cases eq;rfl
    · simp at ho
  · simp at ho

private theorem peer (g : Config) (n : ℕ) (s : State) (i : ℕ) (st : Instance) (msg : W)
    (r : Event × State) (fr : Finish) (c : Cert) (read : parsed st.right msg=some c)
    (hr : r∈(deliverTo g n s i st msg).support) (done_ : r.1.finished=some fr) : fr.peer=c.owner.id := by
  unfold deliverTo at hr
  split at hr
  · simp [rejected] at hr;subst r;contradiction
  split at hr
  next role =>
    split at hr
    · simp [stop] at hr;subst r;contradiction
    next f h =>
      have ec : f.cert=c := by simpa [parsed,role,h] using read
      split at hr
      · simp [stop] at hr;subst r;contradiction
      obtain ⟨ans,hans,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
      cases ans with
      | none => simp [stop] at hr;subst r;contradiction
      | some tuple =>
        obtain ⟨reply,p,k⟩ := tuple
        simp only [PMF.mem_support_pure_iff] at hr
        subst r;cases done_
        exact (response_peer _ _ _ _ _ _ _ _ _ hans).trans (congrArg (fun x : Cert => x.owner.id) ec)
  next role =>
    split at hr
    · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      contradiction
    next f _ =>
      split at hr
      · simp [stop] at hr;subst r;contradiction
      next rep h =>
        have ec : rep.cert=c := by simpa [parsed,role,h] using read
        obtain ⟨ans,hans,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
        cases ans with
        | none => simp [stop] at hr;subst r;contradiction
        | some tuple =>
          obtain ⟨p,k⟩ := tuple
          simp only [PMF.mem_support_pure_iff] at hr
          subst r;cases done_
          exact (accept_peer _ _ _ _ _ _ _ _ hans).trans (congrArg (fun x : Cert => x.owner.id) ec)

theorem submitted (g : Config) (n : ℕ) (q : Fin 7 × W) (s : State) (r : Event × State)
    (fr : Finish) (hr : r∈(step g n q s).support) (done_ : r.1.finished=some fr) :
    ∃ c, incoming q s=some c ∧ check g s.authority.1 c=PMF.pure [true] ∧ c.owner.id=fr.peer := by
  have impossible (out : W) (t : State) (h : r=(event out,t)) : False := by subst r;contradiction
  by_cases op : q.1=3
  · simp [step,op] at hr
    split at hr
    next idx msg e =>
      split at hr
      next matching =>
        split at hr
        next st get =>
          have done' : r.1.finished.isSome=true := by rw [done_];rfl
          obtain ⟨c,hc,verified⟩ := AKEFinishedCertificate.delivery _ _ _ _ _ _ _ hr done'
          refine ⟨c,?_,verified,(peer _ _ _ _ _ _ _ fr _ hc hr done_).symm⟩
          simp only [incoming,op,ne_eq,not_true_eq_false,ite_false,e,bind,Option.bind,not_not_intro matching,get,hc]
        next => simp [rejected] at hr;exact False.elim (impossible _ _ hr)
      next => simp [rejected] at hr;exact False.elim (impossible _ _ hr)
    next => simp [rejected] at hr;exact False.elim (impossible _ _ hr)
  · simp only [step,if_neg op] at hr
    repeat' first | split at hr | unfold register at hr | unfold malicious at hr | unfold openSession at hr |
      (obtain ⟨_,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr) |
      (obtain ⟨_,_,eq⟩ := (PMF.mem_support_map_iff ..).mp hr;exact False.elim (impossible _ _ eq.symm)) |
      (simp only [rejected,PMF.mem_support_pure_iff] at hr;exact False.elim (impossible _ _ hr))

    all_goals change r∈(PMF.pure _).support at hr;rw [PMF.mem_support_pure_iff] at hr;exact False.elim (impossible _ _ hr)

theorem owner (g : Config) (n : ℕ) (A : Machine 7) (cover : Covers g.a.msgLens (certBound g A.time))
    (b : Base) (prior : Sound b.1) (q : Fin 7 × W) (width : q.2.length≤A.time) (r : Event × State)
    (fr : Finish) (hr : r∈(step g n q b.1.1).support) (done_ : r.1.finished=some fr)
    (user : User) (registered : user∈b.1.1.users) (identified : user.cert.owner.id=fr.peer)
    (clean : detect g b.1.1.authority.1 q b=none) :
    ∃ c, incoming q b.1.1=some c ∧ c.owner=user.cert.owner := by
  obtain ⟨c,h,ok,id⟩ := submitted _ _ _ _ _ _ hr done_
  refine ⟨c,h,honest_owner b.1 prior c user registered (identified.trans id.symm) ?_⟩
  by_contra fresh
  have hit := (detected g A cover _ q b c width h).mpr ⟨fresh,ok⟩
  rw [clean] at hit
  contradiction

end Foundations.AKECompletionOrigin
