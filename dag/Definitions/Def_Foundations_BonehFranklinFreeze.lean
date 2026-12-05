import Definitions.Def_Foundations_BonehFranklinAbortAudit

/-! # Presampling the encryption header in the stopped simulator
Only a legal marked challenge reads the reserved scalar. The encryption
coins can therefore be drawn before running the machine. Other ports can
continue changing their private ROM state after that single use.
-/
namespace Foundations.BonehFranklin.Freeze
open SigabaNeo Cslib IndexedSimulator
open ROM (Word)
abbrev Port := Fin 3 × Word
abbrev Plan (S : Type) := Port → S → PMF ((Word ⊕ Word) × S)
noncomputable def serve {S : Type} (plan : Plan S) (body : Word → PMF Word) (q : Port) (s : S) :=
  (plan q s).bind fun r => match r.1 with
    | .inl w => PMF.pure (w,r.2)
    | .inr m => (body m).map (·,r.2)

/-- A common random seed suffices for every run in which only one
encryption request is serviced, including runs with no encryption. -/
theorem once {S R α : Type} (μ : PMF R) (enc : R → Word → PMF Word) (plan : Plan S)
    (used : S → Bool) (law : ∀ q s r, r∈(plan q s).support →
      (used s=true → r.1.isLeft ∧ used r.2=true) ∧ (r.1.isRight → used r.2=true))
    (prog : ProbOracleComp (fun _ : Port => Word) α) (s : S) :
    ProbOracleComp.runWith (serve plan (fun m => μ.bind (fun v => enc v m))) prog s =
      μ.bind fun v => ProbOracleComp.runWith (serve plan (enc v)) prog s := by
  let late := serve plan (fun m => μ.bind (fun v => enc v m))
  let early := fun v => serve plan (enc v)
  have done (v : R) (pr : ProbOracleComp (fun _ : Port => Word) α) (st : S) (dead : used st=true) :
      ProbOracleComp.runWith late pr st=ProbOracleComp.runWith (early v) pr st := by
    induction pr using ProbOracleComp.induction generalizing st with
    | pure => rfl
    | sample_bind n k ih =>
      simp only [ProbOracleComp.runWith_sample_bind]
      exact congrArg _ (funext fun i => ih i st dead)
    | query_bind q k ih =>
      simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,late,early,serve,PMF.bind_bind]
      apply RSATDF.MachAssembly.bind_congr_support
      rintro ⟨w,st'⟩ hw
      obtain ⟨left,h⟩ := (law q st _ hw).1 dead
      cases w with
      | inl ans => simp only [PMF.pure_bind];exact ih ans _ h
      | inr m => cases left
  change ProbOracleComp.runWith late prog s=μ.bind fun v => ProbOracleComp.runWith (early v) prog s
  induction prog using ProbOracleComp.induction generalizing s with
  | pure => simp
  | sample_bind n k ih =>
    simp only [ProbOracleComp.runWith_sample_bind]
    rw [PMF.bind_comm μ]
    exact congrArg _ (funext fun i => ih i s)
  | query_bind q k ih =>
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,late,early,serve,PMF.bind_bind]
    rw [PMF.bind_comm μ]
    apply RSATDF.MachAssembly.bind_congr_support
    rintro ⟨w,st⟩ hw
    cases w with
    | inl ans => simp only [PMF.pure_bind];exact ih ans st
    | inr m =>
      have h := (law q s _ hw).2 rfl
      simp only [PMF.map_bind,PMF.bind_bind,PMF.bind_map,Function.comp_def]
      congr 1;funext v
      congr 1;funext ans
      exact done v (k ans) st h

noncomputable def msg (q : Port) (b : Bool) := match IBE.parsePrivate q.2 with
  | some (_,m,_,n) => if b then n else m
  | none => []

noncomputable def plan (P : CP) (p : IBE.Params) (d : Ticket) (key : Fin P.val.q → Word)
    (idx : ℕ) (b : Bool) : Plan (IndexedSimulator.State P) := fun q s =>
  (dispatch P p d key (fun _ => PMF.pure []) idx b q s).map fun r =>
    (if !s.native.challenged && r.2.native.challenged then Sum.inr (msg q b) else Sum.inl r.1,r.2)

theorem compiled_step (P : CP) (p : IBE.Params) (d : Ticket) (key : Fin P.val.q → Word)
    (idx : ℕ) (b : Bool) (enc : Word → PMF Word) (q : Port) (s : IndexedSimulator.State P) :
    serve (plan P p d key idx b) enc q s=dispatch P p d key enc idx b q s := by
  have pureStep (w : Word) (st : IndexedSimulator.State P) (same : st.native.challenged=s.native.challenged) :
      (if !s.native.challenged && st.native.challenged then Sum.inr (msg q b) else Sum.inl w) = Sum.inl w := by
    cases hs : s.native.challenged <;> simp [same,hs]
  have logged (pub : Bool) (i : Word) : (record P pub i s).native=s.native := by cases pub <;> rfl
  have getN (pub : Bool) (i : Word) (z : Option (CompletedPorts.S P) × IndexedSimulator.State P)
      (hz : z∈(IndexedSimulator.get P idx i (record P pub i s)).support) : z.2.native=s.native :=
    (AbortAudit.get_info P idx i _ z hz).2.2.1.trans (logged pub i)
  simp only [serve,plan,PMF.bind_map,Function.comp_def]
  unfold dispatch
  split
  · simp [pureStep]
  split
  · split
    · simp only [PMF.bind_map,Function.comp_def,PMF.map,PMF.bind_bind,PMF.pure_bind]
      apply RSATDF.MachAssembly.bind_congr_support;intro z hz
      rw [pureStep _ _ (congrArg IBE.GameState.challenged (getN true _ z hz))]
    · simp [pureStep,logged]
  split
  · split
    · simp only [PMF.bind_map,Function.comp_def,PMF.map,PMF.bind_bind,PMF.pure_bind]
      apply RSATDF.MachAssembly.bind_congr_support;intro z hz
      rcases z with ⟨_|v,st⟩
      · have h := getN false _ (none,st) hz
        simp [pureStep,show st.native.challenged=s.native.challenged from congrArg _ h]
      · simp [pureStep]
    · simp [pureStep]
  split
  · rename_i i m j n parse
    split
    · rename_i ok
      simp only [PMF.bind_bind]
      apply RSATDF.MachAssembly.bind_congr_support
      intro z hz
      rcases z with ⟨_|v,st⟩
      · simp [ok.1,msg,parse,PMF.pure_map]
      · have h := getN false _ (some v,st) hz
        simp [pureStep,show st.native.challenged=s.native.challenged from congrArg _ h]
    · simp [pureStep]
  · simp [pureStep]

theorem stays (P : CP) (p : IBE.Params) (d : Ticket) (key : Fin P.val.q → Word)
    (idx : ℕ) (b : Bool) (q : Port) (s : IndexedSimulator.State P) (h : s.native.challenged=true)
    (z : Word × IndexedSimulator.State P)
    (hz : z∈(dispatch P p d key (fun _ => PMF.pure []) idx b q s).support) : z.2.native.challenged=true := by
  have flags (pub : Bool) (i : Word) (r : Option (CompletedPorts.S P) × IndexedSimulator.State P)
      (hr : r∈(IndexedSimulator.get P idx i (record P pub i s)).support) : r.2.native.challenged=true := by
    have he := (AbortAudit.get_info P idx i _ _ hr).2.2.1
    cases pub <;> exact (congrArg IBE.GameState.challenged he).trans h
  unfold dispatch at hz
  split at hz
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz;exact h
  split at hz
  · split at hz
    · obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;exact flags true _ r hr
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz;exact h
  split at hz
  · split at hz
    · obtain ⟨⟨v,t⟩,ht,hs⟩ := (PMF.mem_support_map_iff ..).mp hz
      cases v with
      | none => subst z;exact flags false _ (none,t) ht
      | some r => subst z;exact h
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz;exact h
  split at hz
  · simp only [h,reduceCtorEq,false_and,ite_false,PMF.mem_support_pure_iff] at hz
    subst z;exact h
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz;exact h

theorem adaptive {R : Type} (P : CP) (p : IBE.Params) (d : Ticket) (key : Fin P.val.q → Word)
    (idx : ℕ) (b : Bool) (enc : R → Word → PMF Word) (μ : PMF R) (A : Machine 3) (input : Word) :
    A.runWith (dispatch P p d key (fun m => μ.bind fun v => enc v m) idx b) input {} =
      μ.bind fun v => A.runWith (dispatch P p d key (enc v) idx b) input {} := by
  have law (q s r) (hr : r∈(plan P p d key idx b q s).support) :
      (s.native.challenged=true → r.1.isLeft ∧ r.2.native.challenged=true) ∧
        (r.1.isRight → r.2.native.challenged=true) := by
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    cases hs : s.native.challenged <;> cases ht : z.2.native.challenged <;> simp [hs,ht]
    exact False.elim (by simpa [ht] using stays P p d key idx b q s hs z hz)
  have h := once μ enc (plan P p d key idx b) (fun s => s.native.challenged) law (A.machine.runOracle A.time input) {}
  have e (f : Word → PMF Word) : serve (plan P p d key idx b) f=dispatch P p d key f idx b :=
    funext fun q => funext (compiled_step P p d key idx b f q)
  simpa only [e,Machine.runWith] using h

end Foundations.BonehFranklin.Freeze
