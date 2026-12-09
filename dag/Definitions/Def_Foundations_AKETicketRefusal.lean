import Definitions.Def_Foundations_AKETicketGuard

/-! # Verification-free rejection in the guarded OnlineTTP experiment
The guarded adaptive host treats every unissued ticket as an immediate
normal session abort. Its observable law equals the flagged comparison
experiment even though its rejection path needs neither the long-term MAC
secret nor the encryption secret.
-/
namespace Foundations.AKETicketRefusal
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOnlineTickets AKEOnlineDriver AKEJournalHost AKETicketJournal AKETicketMiss
open AKEWireCheck

private theorem rejected (g : Scheme) (n i : ℕ) (st : Session) (w : W) (store : Store) (b : Books g) (a : Attempt)
    (packet : pending n i st w=some a) (miss : b.val.lookup (index a.st.longTerm a.peer a.p a.q a.ticket)=none)
    (r : Event × Store) (hr : r∈(AKEJournalHost.receive g n store b i st w).support) (failed : r.1.finished.isSome=false) :
    r=abort store a.sid a.st a.wire := by
  unfold pending at packet
  split at packet
  next p phase =>
    cases f : fields 4 w with
    | none => simp [f] at packet
    | some xs =>
      simp only [f,bind,Option.bind] at packet
      split at packet
      next c t peer q xsEq =>
        split at packet
        next width =>
          cases packet
          simp [AKEJournalHost.receive,phase,f,width,cached,miss,consume] at hr
          obtain ⟨key,_,eq⟩ := hr
          cases key <;> cases eq
          · rfl
          · contradiction
        next => contradiction
      next => contradiction
  next peer p q phase =>
    cases f : fields 2 w with
    | none => simp [f] at packet
    | some xs =>
      simp only [f,bind,Option.bind] at packet
      split at packet
      next c t xsEq =>
        cases packet
        simp [AKEJournalHost.receive,phase,f,cached,miss,consume] at hr
        obtain ⟨key,_,eq⟩ := hr
        cases key <;> cases eq
        · rfl
        · contradiction
      next => contradiction
  next => contradiction

theorem aborts (g : Scheme) (T n : ℕ) (C : Context g T n) (q : Fin 7 × W) (s : Host g) (a : Attempt)
    (miss : missing n q s=some a) (r : Event × Host g) (hr : r∈(AKEJournalHost.step g T n C q s).support)
    (failed : r.1.finished.isSome=false) : r=denied s a := by
  obtain ⟨present,absent⟩ := Option.filter_eq_some_iff.mp miss
  have missingKey : s.2.val.lookup (index a.st.longTerm a.peer a.p a.q a.ticket)=none := by simpa using absent
  unfold seen at present
  split at present
  · contradiction
  next port =>
    have op : q.1=3 := by simpa using port
    cases f : fields 2 q.2 with
    | none => simp [f] at present
    | some xs =>
      simp only [f,bind,Option.bind] at present
      split at present
      next _ idx w =>
        split at present
        · contradiction
        next canon =>
          have ix : idx=unary idx.length := by simpa using canon
          cases live : s.1.sessions[idx.length]? with
          | none => simp [live] at present
          | some st =>
            simp only [live,Option.bind] at present
            simp [AKEJournalHost.step,op,AKEJournalHost.route,f,if_pos ix,live,PMF.mem_support_map_iff] at hr
            obtain ⟨u,t,ht,rfl,rfl,rfl⟩ := hr
            have e := rejected g n idx.length st w {s.1 with ticks:=s.1.ticks+1} s.2 a present missingKey (u,t) ht failed
            exact congrArg (fun z => (z.1,z.2,s.2)) e
      next => contradiction

noncomputable def guarded (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal : Bool)
    (query : Fin 7 × W) (s : AKETicketGuard.Full g) :=
  match missing n query s.1 with
  | some a => AKETicketGuard.finish g T n C pf ideal query s (denied s.1 a)
  | none => deliver (AKEJournalHost.driver g T n C) pf (uniformWord g.keyLen) static ideal query s

theorem erase (g : Scheme) (T n : ℕ) (C : Context g T n) (pf : Partner) (ideal : Bool) (q : Fin 7 × W)
    (s : AKETicketGuard.Full g) :
    (AKETicketGuard.call g T n C pf ideal true q s).map (Prod.map id Prod.fst)=guarded g T n C pf ideal q s := by
  unfold AKETicketGuard.call guarded
  cases hm : missing n q s.1 with
  | none =>
    rw [←AKETicketGuard.route,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro r _
    rw [PMF.map_comp]
    exact PMF.map_id _
  | some a =>
    dsimp only
    rw [PMF.map_bind,←PMF.bind_const (AKEJournalHost.step g T n C q s.1)
      (AKETicketGuard.finish g T n C pf ideal q s (denied s.1 a))]
    apply Probability.PMF.bind_congr_on_support
    intro r hr
    cases done_ : r.1.finished.isSome with
    | false =>
      have e := aborts g T n C q s.1 a hm r hr done_
      simp only [Bool.true_and,done_,Bool.false_eq_true,ite_false,e,PMF.map_comp]
      exact PMF.map_id _
    | true =>
      simp only [Bool.true_and,done_,ite_true,PMF.map_comp]
      exact PMF.map_id _

theorem gap (g : Scheme) (n : ℕ) (A : Machine 7) (C : Context g A.time n)
    (pf : Partner) (ideal : Bool) (params : W) :
    |((experiment (AKEOnlineDriver.driver g n) pf (uniformWord g.keyLen) static ideal A params) [true]).toReal -
      (((A.runWith (guarded g A.time n C pf ideal) (encodeTuple [params,[]])
        ((({},empty g),[]) : AKETicketGuard.Full g)).map Prod.fst) [true]).toReal| ≤
      prob (AKETicketGuard.monitor g n A C pf ideal false params) (fun r => r.2.2=true) := by
  have eq := ProbOracleComp.runWith_withBadFlag_map_fst (AKETicketGuard.call g A.time n C pf ideal true)
    (guarded g A.time n C pf ideal) (erase g A.time n C pf ideal)
    (A.machine.runOracle A.time (encodeTuple [params,[]])) ((({},empty g),[]) : AKETicketGuard.Full g) false
  have out : (AKETicketGuard.monitor g n A C pf ideal true params).map Prod.fst =
      (A.runWith (guarded g A.time n C pf ideal) (encodeTuple [params,[]])
        ((({},empty g),[]) : AKETicketGuard.Full g)).map Prod.fst := by
    simpa [AKETicketGuard.monitor,Machine.runWith,PMF.map_comp,Function.comp_def] using congrArg (PMF.map Prod.fst) eq
  rw [←out]
  exact AKETicketGuard.gap g n A C pf ideal params

end Foundations.AKETicketRefusal
