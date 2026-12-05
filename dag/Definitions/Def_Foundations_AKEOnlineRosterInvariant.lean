import Definitions.Def_Foundations_AKEOnlineCredentialBirthday

/-! Lift the enrollment birthday estimate to a failure probability for actual
registered long-term credentials after any adaptive seven-channel execution. -/
namespace Foundations.AKEOnlineRosterInvariant
open SigabaNeo Cslib AKEPartner AKEOnlineTickets AKEExperiment AKEOnlineDriver AKETicketJournal
open AKEOnlineAdaptiveEnrollment AKEOnlineCipherHybrid AKEOnlinePublicJournal AKEOnlineCredentialBirthday

set_option maxHeartbeats 1600000
private theorem opened (s : Store) (w : W) : (openSession w s).2.registry=s.registry := by
  unfold openSession
  split <;> (repeat' split) <;> rfl

private theorem consumed (g : Scheme) (s : Store) (i : ℕ) (st : Session) (w peer p q : W) (t : Ticket)
    (z : Event × Store) (hz : z∈(consume g s i st w peer p q t).support) : z.2.registry=s.registry := by
  obtain ⟨o,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  cases o <;> rfl

private theorem cached_reg (g : Scheme) (b : Book) (s : Store) (i : ℕ) (st : Session) (w peer p q : W) (t : Ticket)
    (z : Event × Store) (hz : z∈(cached g b s i st w peer p q t).support) : z.2.registry=s.registry := by
  unfold cached at hz
  split at hz
  · rw [PMF.mem_support_pure_iff] at hz;subst z;rfl
  · exact consumed _ _ _ _ _ _ _ _ _ _ hz

private theorem delivered (g : Scheme) (n : ℕ) (s : Store) (i : ℕ) (st : Session) (w : W)
    (z : Event × Store) (hz : z∈(deliverTo g n s i st w).support) : z.2.registry=s.registry := by
  unfold deliverTo at hz
  repeat' split at hz
  all_goals first
    | exact consumed _ _ _ _ _ _ _ _ _ _ hz
    | rw [PMF.mem_support_pure_iff] at hz;subst z;rfl
    | obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;rfl

private theorem received (g : Scheme) (n : ℕ) (s : Store) (b : Book) (i : ℕ) (st : Session) (w : W)
    (z : Event × Store) (hz : z∈(receiveRaw g n s b i st w).support) : z.2.registry=s.registry := by
  unfold receiveRaw at hz
  repeat' split at hz
  all_goals first
    | exact cached_reg _ _ _ _ _ _ _ _ _ _ _ hz
    | exact delivered _ _ _ _ _ _ _ hz
    | rw [PMF.mem_support_pure_iff] at hz;subst z;rfl

private theorem routed (g : Scheme) (n : ℕ) (s : Store) (b : Book) (w : W)
    (z : Event × Store) (hz : z∈(routeRaw g n s b w).support) : z.2.registry=s.registry := by
  unfold routeRaw at hz
  repeat' split at hz
  all_goals first
    | exact received _ _ _ _ _ _ _ _ hz
    | rw [PMF.mem_support_pure_iff] at hz;subst z;rfl

theorem unchanged (g : Scheme) (T n stage : ℕ) (pf : Partner) (ideal : Bool) (q : Fin 7 × W)
    (s : Base) (no : ¬enrolled q) (z : W × Base) (hz : z∈(original g T n stage pf ideal q s).support) :
    z.2.1.1.registry=s.1.1.registry := by
  let d := AKETicketUserHybrid.driver g T n stage
  have obs : z.2.1∈((d.step q s.1).map Prod.snd).support := by
    rw [←observation d pf (uniformWord g.keyLen) static ideal q s.1 s.2]
    exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩
  obtain ⟨r,hr,eq⟩ := (PMF.mem_support_map_iff ..).mp obs
  change r.2=z.2.1 at eq
  rw [←eq]
  have h0 : q.1≠0 := fun h => no (Or.inl h)
  have h1 : q.1≠1 := fun h => no (Or.inr h)
  by_cases issueQ : q.1=4
  · simp only [d,AKETicketUserHybrid.driver,issueQ,ite_true,AKETicketUserHybrid.issuer,AKEOnlineHybridIssuer.issueWith] at hr
    obtain ⟨o,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    rfl
  · simp only [d,AKETicketUserHybrid.driver,issueQ,ite_false,machine] at hr
    split at hr
    next ok =>
      simp only [raw,issueQ,ite_false] at hr
      obtain ⟨b,hb,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      by_cases delivery : q.1=3
      · simp only [delivery,ite_true] at hb
        exact routed g n {s.1.1 with ticks:=s.1.1.ticks+1} s.1.2 q.2 b hb
      · simp only [delivery,ite_false,AKEOnlineDriver.step,h0,h1,issueQ] at hb
        split at hb <;> rw [PMF.mem_support_pure_iff] at hb <;> subst b
        · exact opened ..
        · rfl
    next a abnormal => rw [PMF.mem_support_pure_iff] at hr;subst r;rfl

def Valid (mac : Bool) (s : Monitor) := ¬s.bad=true →
  determines mac s.base.1.1.registry ∧
    ∀ u,registered s.base.1.1.registry u → credential mac u∈s.seen

private theorem store_reg (s : Base) (id : W) (u : Keys) (c : Bool) :
    (store s id u c).2.1.1.registry=s.1.1.registry ∨
    (store s id u c).2.1.1.registry=(id,u)::s.1.1.registry := by
  unfold store
  cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> split <;> simp [trace]

theorem preserve (g : Scheme) (T n stage : ℕ) (pf : Partner) (ideal mac : Bool) (q : Fin 7 × W)
    (s : Monitor) (hv : Valid mac s) (z : W × Monitor) (hz : z∈(call g T n stage pf ideal mac q s).support) :
    Valid mac z.2 := by
  obtain ⟨k,_,h⟩ := (PMF.mem_support_bind_iff ..).mp hz
  obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  intro clean
  change ¬(s.bad || decide (k∈s.seen))=true at clean
  have c : ¬s.bad=true := by simp_all
  have kfresh : k∉s.seen := by simp_all
  obtain ⟨det,known⟩ := hv c
  change determines mac x.2.1.1.registry ∧ ∀ u,registered x.2.1.1.registry u → credential mac u∈insert k s.seen
  have same (eq : x.2.1.1.registry=s.base.1.1.registry) : determines mac x.2.1.1.registry ∧
      ∀ u,registered x.2.1.1.registry u → credential mac u∈insert k s.seen := by
    rw [eq];exact ⟨det,fun u h => Finset.mem_insert_of_mem (known u h)⟩
  by_cases reg : enrolled q
  · have updated (u : Keys) (hu : credential mac u=k) (eq : x=store s.base q.2 u (decide (q.1=1))) :
        determines mac x.2.1.1.registry ∧ ∀ v,registered x.2.1.1.registry v → credential mac v∈insert k s.seen := by
      have shape := store_reg s.base q.2 u (decide (q.1=1))
      rw [←eq] at shape
      rcases shape with no|yes
      · exact same no
      · rw [yes]
        refine ⟨enroll_fresh _ _ _ _ det (fun v hv e => kfresh (by rw [←hu,e];exact known v hv)),?_⟩
        rintro v ⟨id,hm⟩
        rcases List.mem_cons.mp hm with hh|prior
        · cases hh;simpa [hu]
        · exact Finset.mem_insert_of_mem (known v ⟨id,prior⟩)
    cases mac <;> simp only [one,reg,ite_true,Bool.false_eq_true,ite_false] at hx <;>
      obtain ⟨other,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx <;> exact updated _ rfl rfl
  · simp [one,reg] at hx
    exact same (unchanged g T n stage pf ideal q s.base reg x hx)

theorem ambiguity (g : Scheme) (n stage : ℕ) (pf : Partner) (ideal mac : Bool) (A : Machine 7) (params : W) :
    (A.runWith (original g A.time n stage pf ideal) (encodeTuple [params,[]]) ((({},[]),[]) : Base)).toOuterMeasure
      {z | ¬determines mac z.2.1.1.registry} ≤
      (A.time.choose 2 : ℕ)*((1:ENNReal)/2^(width g (!mac))) := by
  let s : Base := (({},[]),[])
  let w := encodeTuple [params,[]]
  let m : Monitor := {base:=s}
  let H := call g A.time n stage pf ideal mac
  have start : Valid mac m := by
    simp [Valid,m,s,determines,registered]
  have inv (z : W × Monitor) (h : z∈(A.runWith H w m).support) : Valid mac z.2 :=
    ProbOracleComp.runWith_invariant H (Valid mac)
      (fun q st hs a st' h' => preserve g _ n stage pf ideal mac q st hs (a,st') h')
      (A.machine.runOracle A.time w) m start z.1 z.2 h
  rw [←projection g A.time n stage pf ideal mac A w s,PMF.toOuterMeasure_map_apply]
  apply le_trans _ (bound g A.time n stage pf ideal mac A w s)
  apply PMF.toOuterMeasure_mono
  intro z hz
  by_contra clean
  exact hz.1 ((inv z hz.2 clean).1)

end Foundations.AKEOnlineRosterInvariant
