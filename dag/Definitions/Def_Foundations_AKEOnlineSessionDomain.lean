import Definitions.Def_Foundations_AKEOnlineForgeryMonitor

/-! Bounds on every live OnlineTTP waiting phase, including arbitrary
adversarially opened sessions and malformed delivery packets. -/
namespace Foundations.AKEOnlineSessionDomain
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKETicketMiss AKEWireCheck

def phaseOK (T n : ℕ) : Phase → Prop
  | .leftWait p => p.length=n
  | .rightWait peer p q => peer.length≤T ∧ p.length=n ∧ q.length=n
  | _ => True
def Good (T n : ℕ) (s : Store) := ∀ st∈s.sessions,phaseOK T n st.phase

private theorem field {k : ℕ} {w v : W} {xs : List W} (ok : fields k w=some xs) (mem : v∈xs) :
    v.length≤w.length := AKERegistrationDomains.field ((canonical _ _).symm.trans ok) mem

theorem written (T n : ℕ) (s : Store) (i : ℕ) (st : Session) (f : Phase) (w a : W) (j : ℕ)
    (old : Good T n s) (ok : phaseOK T n f) : Good T n (write s i st f w a j) := by
  intro z hz
  change z∈s.sessions.set i {st with phase:=f} at hz
  rcases List.mem_or_eq_of_mem_set hz with h|rfl
  · exact old _ h
  · exact ok

private theorem closing (g : Scheme) (T n : ℕ) (s : Store) (i : ℕ) (st : Session) (w peer p q : W) (t : Ticket)
    (z : Event × Store) (hz : z∈(consume g s i st w peer p q t).support) (old : Good T n s) : Good T n z.2 := by
  obtain ⟨k,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  cases k <;> apply written _ _ _ _ _ .closed _ _ _ old trivial

theorem delivery (g : Scheme) (T n : ℕ) (s : Store) (i : ℕ) (st : Session) (w : W) (z : Event × Store)
    (old : Good T n s) (budget : w.length≤T) (hz : z∈(deliverTo g n s i st w).support) : Good T n z.2 := by
  unfold deliverTo at hz
  split at hz
  next =>
    rw [PMF.mem_support_pure_iff] at hz;subst z;exact old
  next =>
    split at hz
    next =>
      split at hz
      next rp peer h =>
        split at hz
        next length =>
          obtain ⟨rq,draw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
          apply written _ _ _ _ _ (.rightWait _ _ _) _ _ _ old
          exact ⟨(field h (by simp)).trans budget,length,BitString.length_of_mem_support_uniformList draw⟩
        next => rw [PMF.mem_support_pure_iff] at hz;subst z;exact written _ _ _ _ _ .closed _ _ _ old trivial
      next => rw [PMF.mem_support_pure_iff] at hz;subst z;exact written _ _ _ _ _ .closed _ _ _ old trivial
    next =>
      obtain ⟨rp,draw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      exact written _ _ _ _ _ (.leftWait rp) _ _ _ old (BitString.length_of_mem_support_uniformList draw)
  all_goals repeat' split at hz
  all_goals first
    | exact closing _ _ _ _ _ _ _ _ _ _ _ _ hz old
    | rw [PMF.mem_support_pure_iff] at hz;subst z;exact written _ _ _ _ _ .closed _ _ _ old trivial

private theorem opened (T n : ℕ) (s : Store) (w : W) (old : Good T n s) : Good T n (openSession w s).2 := by
  unfold openSession
  split <;> (repeat' split) <;> try exact old
  intro st h
  rcases List.mem_append.mp h with h|h
  · exact old _ h
  · simp only [List.mem_singleton] at h
    subst st;trivial

private theorem enrolls (g : Scheme) (T n : ℕ) (s : Store) (c : Bool) (w : W) (z : Event × Store)
    (old : Good T n s) (hz : z∈(enroll g c w s).support) : Good T n z.2 := by
  unfold enroll at hz
  split at hz
  · rw [PMF.mem_support_pure_iff] at hz;subst z;exact old
  · obtain ⟨e,_,h⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨m,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
    cases c <;> exact old

theorem step (g : Scheme) (T n : ℕ) (s : Store) (q : Fin 7 × W) (z : Event × Store) (old : Good T n s)
    (limit : q.2.length≤T) (hz : z∈(AKEOnlineDriver.step g n q s).support) : Good T n z.2 := by
  let t := {s with ticks:=s.ticks+1}
  have same : Good T n t := old
  unfold AKEOnlineDriver.step at hz
  split at hz
  · exact enrolls g T n t _ _ z same hz
  split at hz
  · exact enrolls g T n t _ _ z same hz
  split at hz
  · rw [PMF.mem_support_pure_iff] at hz;subst z;exact opened _ _ _ _ same
  split at hz
  · split at hz
    next idx w h =>
      split at hz
      · dsimp only at hz
        split at hz
        · exact delivery g T n t _ _ w z same ((field h (by simp)).trans limit) hz
        · rw [PMF.mem_support_pure_iff] at hz;subst z;exact same
      · rw [PMF.mem_support_pure_iff] at hz;subst z;exact same
    next => rw [PMF.mem_support_pure_iff] at hz;subst z;exact same
  · split at hz
    · obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;exact same
    · rw [PMF.mem_support_pure_iff] at hz;subst z;exact same

theorem message (g : Scheme) (T n : ℕ) (s : AKEJournalHost.Host g) (q : Fin 7 × W) (a : Attempt)
    (cover : AKEClockDomains.Covers g.mac.msgLens (AKEClockDomains.macBound g T n))
    (old : Good T n s.1) (hq : q.2.length≤T) (hit : missing n q s=some a) :
    MAC.IsMsg g.mac (AKEOnlineTicketForgery.pair a).1 := by
  obtain ⟨present,_⟩ := Option.filter_eq_some_iff.mp hit
  unfold seen at present
  split at present
  · contradiction
  next =>
    cases outer : fields 2 q.2 with
    | none => simp [outer] at present
    | some xs =>
      simp only [outer,bind,Option.bind] at present
      split at present
      next _ idx w =>
        have bound : w.length≤T := (field outer (by simp)).trans hq
        split at present
        · contradiction
        next =>
          cases live : s.1.sessions[idx.length]? with
          | none => simp [live] at present
          | some st =>
            simp only [live,Option.bind] at present
            have inv := old st (List.mem_of_getElem? live)
            unfold pending at present
            split at present
            next p phase =>
              cases parse : fields 4 w with
              | none => simp [parse] at present
              | some ys =>
                simp only [parse,bind,Option.bind] at present
                split at present
                next _ c tag peer rq =>
                  split at present
                  next len =>
                    cases present
                    have ip := (field parse (by simp : peer∈_)).trans bound
                    have ic := (field parse (by simp : c∈_)).trans bound
                    have np : p.length=n := by simpa [phase,phaseOK] using inv
                    apply cover
                    simp [AKEOnlineTicketForgery.pair,AKEOnlineTickets.message,GGM.length_encodeTuple',AKEClockDomains.macBound]
                    omega
                  next => contradiction
                next => contradiction
            next peer p rq phase =>
              cases parse : fields 2 w with
              | none => simp [parse] at present
              | some ys =>
                simp only [parse,bind,Option.bind] at present
                split at present
                next _ c tag =>
                  cases present
                  have ic := (field parse (by simp : c∈_)).trans bound
                  have bound' : peer.length≤T ∧ p.length=n ∧ rq.length=n := by simpa [phase,phaseOK] using inv
                  apply cover
                  simp [AKEOnlineTicketForgery.pair,AKEOnlineTickets.message,GGM.length_encodeTuple',AKEClockDomains.macBound]
                  omega
                next => contradiction
            next => contradiction
      next => contradiction

end Foundations.AKEOnlineSessionDomain
