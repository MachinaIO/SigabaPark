import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import Definitions.Def_Foundations_OAEPChallengeReadHit
import Definitions.Def_Foundations_OAEPLazyPublic

/-! Trapdoor-free SAEP+ decryption does not discover the hidden seed on
its own. Before a public checksum address reveals the seed, the complete
decryption scan has identical transitions across the challenge hop. -/
namespace Foundations.SAEPSearchReadHit
open SigabaNeo Cslib ROM OAEPJournalInterpreter OAEPSharedScripts OAEPTranscriptSearch
open OAEPChecksumSearch OAEPChallengeReadHit
open OAEPPlusROM

def targets (m r : Word) : Set Word := {false::false::r,false::true::(m++r)}

private theorem ask_eq (w : Widths) (st altered : ROM.State) (x m r : Word) (a b : Bool) (n : ℕ)
    (off : a::b::x∉targets m r) (same : ∀ z,z∉targets m r → st.table.lookup z=altered.table.lookup z)
    (s : ROM.State) :
    ProbOracleComp.runWith (handler (params w) st) (ask a b n x) s =
      ProbOracleComp.runWith (handler (params w) altered) (ask a b n x) s := by
  have eq : handler (params w) st (false,a::b::x) s=handler (params w) altered (false,a::b::x) s := by
    simp [handler,attach,List.lookup_append,same _ off]
  simp only [ask,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,eq]

theorem candidate (w : Widths) (st altered : ROM.State) (m r u v : Word)
    (different : u≠r) (lengths : u.length=r.length)
    (same : ∀ z,z∉targets m r → st.table.lookup z=altered.table.lookup z) (s : ROM.State) :
    ProbOracleComp.runWith (handler (params w) st) (padScript true w v u) s =
      ProbOracleComp.runWith (handler (params w) altered) (padScript true w v u) s := by
  have ne : v++u≠m++r := by
    intro eq
    have l := congrArg List.length eq
    simp only [List.length_append,lengths] at l
    have lens : v.length=m.length := by omega
    have ends := congrArg (List.drop v.length) eq
    simp only [List.drop_left] at ends
    rw [lens,List.drop_left] at ends
    exact different ends
  have seed : false::false::u∉targets m r := by simp [targets,different]
  have check : false::true::(v++u)∉targets m r := by simp [targets,ne]
  simp only [padScript,ite_true,ProbOracleComp.runWith_bind,
    ask_eq w st altered (v++u) m r false true w.tag check same,
    ask_eq w st altered u m r false false (w.msg+w.tag) seed same,ProbOracleComp.runWith_pure]

theorem search (w : Widths) (st altered : ROM.State) (m r : Word) (hr : r.length=w.seed)
    (same : ∀ z,z∉targets m r → st.table.lookup z=altered.table.lookup z)
    (F : Word → Word) (y : Word) (log : List Word)
    (miss : ∀ addr∈log, addr.drop (2+w.msg)≠r) (s : ROM.State) :
    ProbOracleComp.runWith (handler (params w) st) (scan true w F y (log.filterMap (splitKey true w))) s =
      ProbOracleComp.runWith (handler (params w) altered) (scan true w F y (log.filterMap (splitKey true w))) s := by
  have good : ∀ v∈log.filterMap (splitKey true w),v.1≠r ∧ v.1.length=r.length := by
    intro v hv
    obtain ⟨addr,hm,eq⟩ := List.mem_filterMap.mp hv
    obtain ⟨a,b,haddr⟩ := fields true w addr v.1 v.2 eq
    refine ⟨?_,a.trans hr.symm⟩
    have neq := miss addr hm
    rw [haddr] at neq
    change (false::true::(v.2++v.1)).drop (2+w.msg)≠r at neq
    rw [Nat.add_comm 2,←b] at neq
    simpa using neq
  generalize log.filterMap (splitKey true w)=rs at good ⊢
  induction rs generalizing s with
  | nil => rfl
  | cons v rs ih =>
    rcases v with ⟨u,v⟩
    obtain ⟨diff,len⟩ := good _ (List.mem_cons_self ..)
    simp only [scan,ProbOracleComp.runWith_bind,candidate w st altered m r u v diff len same]
    apply Probability.PMF.bind_congr_on_support
    intro z _
    split
    · rfl
    · exact ih _ (fun a ha => good a (List.mem_cons_of_mem _ ha))
open Cslib.Probability Cslib.Interactive OAEPSharedPorts
open scoped ENNReal

theorem fresh (w : Widths) (st altered : ROM.State) (m r : Word) (hr : r.length=w.seed)
    (same : ∀ z,z∉targets m r → st.table.lookup z=altered.table.lookup z)
    (F : Word → Word) (msg : Word) (s : ROM.State) :
    CloseTo (ProbOracleComp.runWith (handler (params w) st) (OAEPSharedPorts.fresh true w F msg) s)
      (ProbOracleComp.runWith (handler (params w) altered) (OAEPSharedPorts.fresh true w F msg) s)
      ((2:ℝ≥0∞)^w.seed)⁻¹ := by
  simp only [OAEPSharedPorts.fresh,ProbOracleComp.runWith_sample_bind,bits_law]
  apply (CloseTo.bind_of_eq_on _ _ _ {r} ?_).mono
  · rw [PMF.toOuterMeasure_apply_singleton]
    simpa [one_div] using BitString.uniformList_apply_le w.seed r 
  · intro u hu miss
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,
      candidate w st altered m r u msg miss ((BitString.length_of_mem_support_uniformList hu).trans hr.symm) same]

theorem service (w : Widths) (st altered : ROM.State) (m r : Word) (hr : r.length=w.seed)
    (same : ∀ z,z∉targets m r → st.table.lookup z=altered.table.lookup z)
    (F : Word → Word) (bit : Bool) (q : Fin 3 × Word) (j : OAEPLazyPublic.Journal)
    (miss : ∀ addr∈j.2,addr.drop (2+w.msg)≠r)
    (off : q.1=2 → q.2∉targets m r) (s : ROM.State) :
    let script := OAEPLazyPublic.service true w F bit q j
    CloseTo (ProbOracleComp.runWith (handler (params w) st) script s)
      (ProbOracleComp.runWith (handler (params w) altered) script s) (((2:ℝ≥0∞)^w.seed)⁻¹) := by
  intro script
  unfold script OAEPLazyPublic.service
  split
  · rename_i pub
    have eq : handler (params w) st (true,q.2) s=handler (params w) altered (true,q.2) s := by
      simp [handler,attach,List.lookup_append,same _ (off pub)]
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,eq]
    exact (CloseTo.refl _).mono zero_le
  split
  · split
    · split
      · simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure]
        exact (fresh w st altered m r hr same F _ s).bind_left _
      · simp only [ProbOracleComp.runWith_pure];exact (CloseTo.refl _).mono zero_le
    · simp only [ProbOracleComp.runWith_pure];exact (CloseTo.refl _).mono zero_le
  split
  · simp only [ProbOracleComp.runWith_pure];exact (CloseTo.refl _).mono zero_le
  · simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_pure,search w st altered m r hr same F q.2 j.2 miss]
    exact (CloseTo.refl _).mono zero_le

abbrev Saved := OAEPLazyPublic.Journal × ROM.State
abbrev Port := Fin 3 × Word
abbrev Kernel := Port → Saved → PMF (Word × Saved)
noncomputable def port (w : Widths) (past : ROM.State) (F : Word → Word) (b : Bool) : Kernel :=
  fun q s => (ProbOracleComp.runWith (handler (params w) past)
    (OAEPLazyPublic.service true w F b q s.1) s.2).map OAEPJournalInterpreter.pack

noncomputable def exposed (w : Widths) (m r : Word) (q : Port) (s : Saved) : Bool := by
  classical
  exact decide ((∃ addr∈s.1.2,addr.drop (2+w.msg)=r) ∨ (q.1=2 ∧ q.2∈targets m r))

noncomputable def marked (trigger : Port → Saved → Bool) (H : Kernel) (q : Port) (s : Saved × Bool) :=
  (H q s.1).map fun z => (z.1,z.2,s.2 || trigger q s.1)

private theorem accumulated {S : Type} (L H : Port → StateT S PMF Word) (ε : ℝ≥0∞)
    (one : ∀ q s,CloseTo (L q s) (H q s) ε) (A : Machine 3) (input : Word) (s : S) :
    CloseTo (A.runWith L input s) (A.runWith H input s) (A.time*ε) := by
  suffices h : ∀ (P : ProbOracleComp (fun _ : Port => Word) Word) n,P.IsQueryBounded n → ∀ u,
      CloseTo (ProbOracleComp.runWith L P u) (ProbOracleComp.runWith H P u) (n*ε) from
    h _ _ (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1 s
  intro P n hb;induction hb with
  | pure a n => intro u;exact (CloseTo.refl _).mono zero_le
  | liftBind q cont n _ ih =>
    intro u;cases q with
    | inl m =>
      change CloseTo (ProbOracleComp.runWith L (ProbOracleComp.sample (OracleComp.query m) >>= cont) u)
        (ProbOracleComp.runWith H (ProbOracleComp.sample (OracleComp.query m) >>= cont) u) _
      rw [ProbOracleComp.runWith_sample_bind,ProbOracleComp.runWith_sample_bind]
      exact CloseTo.bind_right _ (fun x _ => ih x u)
    | inr i =>
      change CloseTo ((L i u).bind _) ((H i u).bind _) _
      apply ((one i u).bind (fun z _ => ih z.1 z.2)).mono
      change ε+n*ε≤((n+1:ℕ):ℝ≥0∞)*ε
      simp [add_mul,add_comm]

theorem adaptive (w : Widths) (st altered : ROM.State) (m r : Word) (hr : r.length=w.seed)
    (same : ∀ z,z∉targets m r → st.table.lookup z=altered.table.lookup z)
    (F : Word → Word) (bit : Bool) (A : Machine 3) (input : Word) (s : Saved) :
    let trigger := exposed w m r
    let L := marked trigger (port w st F bit)
    let H := marked trigger (port w altered F bit)
    CloseTo (A.runWith L input (s,false)) (A.runWith H input (s,false))
      (((A.runWith L input (s,false)).toOuterMeasure {z | z.2.2=true}) +
        A.time*((2:ℝ≥0∞)^w.seed)⁻¹) := by
  classical
  intro trigger L H
  let mid := fun q (u : Saved × Bool) => if u.2 || trigger q u.1 then H q u else L q u
  have flagLaw (B : Kernel) (q : Port) (u : Saved × Bool) (z : Word × Saved × Bool)
      (hz : z∈(marked trigger B q u).support) : z.2.2=(u.2 || trigger q u.1) := by
    obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    rfl
  have agree : ProbOracleComp.IdenticalUntilBad L mid (fun u => u.2=true) := by
    apply OracleComp.IdenticalUntilBad.probOracleComp
    constructor
    · intro q u hu a v hv
      by_cases b : (u.2 || trigger q u.1)=true
      · have zero (B : Kernel) : marked trigger B q u (a,v)=0 := by
          apply (PMF.apply_eq_zero_iff ..).mpr;intro hz
          exact hv ((flagLaw B q u _ hz).trans b)
        simp only [mid,b,ite_true,L,H,zero]
      · simp only [mid,if_neg b]
    · intro q u hu z hz
      rw [flagLaw _ _ _ _ hz,hu];rfl
    · intro q u hu z hz
      simp only [mid,hu,Bool.true_or,ite_true] at hz
      rw [flagLaw _ _ _ _ hz,hu];rfl
  apply (agree.closeTo_run (A.machine.runOracle A.time input) (s,false)).trans
  apply accumulated
  intro q u
  by_cases b : (u.2 || trigger q u.1)=true
  · simp only [mid,b,ite_true];exact (CloseTo.refl _).mono zero_le
  · simp only [mid,b,ite_false]
    have off : ¬((∃ addr∈u.1.1.2,addr.drop (2+w.msg)=r) ∨ (q.1=2 ∧ q.2∈targets m r)) := by
      intro yes;exact b (by simp [trigger,exposed,yes])
    apply CloseTo.map
    apply CloseTo.map
    apply service _ _ _ _ _ hr same
    · intro addr mem eq;exact off (Or.inl ⟨_,mem,eq⟩)
    · intro pub hit;exact off (Or.inr ⟨pub,hit⟩)
end Foundations.SAEPSearchReadHit
