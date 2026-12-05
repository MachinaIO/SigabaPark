import Definitions.Def_Foundations_OAEPRelayExposure

/-! Defer a planted right-mask answer until its first read. The joint
observation retains the answer even if the continuation never reads it.
Erasing its row from the ordinary delta cache matches the cache maintained
by a continuation with the mask already installed in its initial history. -/
namespace Foundations.OAEPDeferredMask
open SigabaNeo Cslib Cslib.Probability ROM OAEPJournalInterpreter OAEPChallengeReadHit
open scoped ENNReal

def erase (q : Word) (s : ROM.State) : ROM.State :=
  {s with table := s.table.filter (fun kv => !decide (kv.1=q))}

theorem other (q x : Word) (ne : x≠q) (tab : Table) :
    (tab.filter (fun kv => !decide (kv.1=q))).lookup x=tab.lookup x := by
  induction tab with
  | nil => rfl
  | cons kv tab ih =>
    obtain ⟨a,y⟩ := kv
    by_cases old : a=q
    · subst a;simp [List.lookup,ih,beq_eq_false_iff_ne.mpr ne]
    · by_cases same : x=a
      · subst x;simp [old,List.lookup]
      · simp [old,List.lookup,ih,beq_eq_false_iff_ne.mpr same]

theorem absent (q : Word) (tab : Table) : (tab.filter (fun kv => !decide (kv.1=q))).lookup q=none := by
  simp [List.lookup_eq_none_iff]; aesop

noncomputable def value (p : Params) (past : ROM.State) (q : Word) (s : ROM.State) : PMF Word :=
  match (s.table++past.table).lookup q with
  | some a => PMF.pure a
  | none => uniformWord p.outLen

noncomputable def draw (p : Params) (past : ROM.State) (q : Word) (s : ROM.State) :=
  (value p past q s).map (fun raw => (raw,erase q s))

noncomputable def planted (p : Params) (past : ROM.State) (q : Word) (i : Raw) (s : Word × ROM.State) :=
  (handler p (OAEPRightExposure.install past q s.1) i s.2).map (fun z => (z.1,s.1,z.2))

private theorem erRec (q : Word) (b : Bool) (s : ROM.State) (x : Word) :
    erase q (record b s x)=record b (erase q s) x := by cases b <;> rfl
private theorem erPut (q x raw : Word) (s : ROM.State) :
    erase q (program s x raw)=if x=q then erase q s else program (erase q s) x raw := by
  by_cases e : x=q <;> simp [erase,program,e]

private theorem atq (past s : ROM.State) (q raw : Word) :
    (attach (OAEPRightExposure.install past q raw) (erase q s)).table.lookup q=some raw := by
  simp [attach,erase,OAEPRightExposure.install,program,record,List.lookup_append,absent,List.lookup]
private theorem off (past s : ROM.State) (q raw x : Word) (ne : x≠q) :
    (attach (OAEPRightExposure.install past q raw) (erase q s)).table.lookup x=(attach past s).table.lookup x := by
  simp [attach,erase,OAEPRightExposure.install,program,record,List.lookup_append,other q x ne,List.lookup,
    beq_eq_false_iff_ne.mpr ne]

theorem transition (p : Params) (past : ROM.State) (q : Word) (fit : q.length≤p.maxInput) (i : Raw) (s : ROM.State) :
    ((handler p past i s).bind fun z => (draw p past q z.2).map (z.1,·)) =
    (draw p past q s).bind (planted p past q i) := by
  obtain ⟨b,x⟩ := i
  have keep (y : Word) : value p past q (record b s y)=value p past q s := by cases b <;> rfl
  by_cases same : x=q
  · subst x
    have ins (y : Word) : value p past q (program (record b s q) q y)=PMF.pure y := by
      cases b <;> simp [value,program,record,List.lookup]
    cases old : (attach past s).table.lookup q with
    | none =>
      have h : value p past q s=uniformWord p.outLen := by unfold value;rw [show (s.table++past.table).lookup q=none from old]
      simp [handler,fit,old,planted,atq,draw,ins,h,erPut,erRec,PMF.map,PMF.bind_bind,Function.comp_def]
    | some a =>
      have h : value p past q s=PMF.pure a := by unfold value;rw [show (s.table++past.table).lookup q=some a from old]
      simp [handler,fit,old,planted,atq,draw,keep,h,erRec,PMF.map,PMF.bind_bind,Function.comp_def]
  · have ins (y : Word) : value p past q (program (record b s x) x y)=value p past q s := by
      cases b <;> simp [value,program,record,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm same)]
    by_cases len : x.length≤p.maxInput
    · cases h : (attach past s).table.lookup x with
      | none =>
        simp [handler,len,planted,off _ _ _ _ _ same,h,draw,keep,ins,erPut,same,erRec,PMF.map,PMF.bind_bind,Function.comp_def]
        apply PMF.bind_comm
      | some a =>
        simp [handler,len,planted,off _ _ _ _ _ same,h,draw,keep,erRec,PMF.map,PMF.bind_bind,Function.comp_def]
    · simp [handler,len,planted,draw,keep,erRec,PMF.map,PMF.bind_bind,Function.comp_def]


/-- Joint law of the retained answer, client result and simulator query log. -/
theorem replay {α : Type} (p : Params) (past : ROM.State) (q : Word) (fit : q.length≤p.maxInput)
    (fresh : past.table.lookup q=none) (P : Script α) :
    ((OAEPRelayExposure.replay p past P).bind fun z =>
      (value p past q z.2).map fun raw => (raw,z.1,z.2.publicLog)) =
    (uniformWord p.outLen).bind fun raw =>
      (OAEPRelayExposure.replay p (OAEPRightExposure.install past q raw) P).map
        (fun z => (raw,z.1,z.2.publicLog)) := by
  let K := fun i : Raw => planted p past q (true,i.2)
  have sim := ProbOracleComp.runWith_simulation (OAEPRelayExposure.relay p past) K
    (draw p past q) (fun i s => transition p past q fit (true,i.2) s) P empty
  let obs := fun z : α × Word × ROM.State => (z.2.1,z.1,z.2.2.publicLog)
  have obsLaw := congrArg (PMF.map obs) sim
  have initial : draw p past q empty=(uniformWord p.outLen).map (fun a => (a,empty)) := by
    simp [draw,value,empty,fresh,erase]
  rw [initial,PMF.bind_map] at obsLaw
  simp only [PMF.map_bind,PMF.map_comp,draw,Function.comp_def] at obsLaw
  apply obsLaw.trans
  apply Probability.PMF.bind_congr_on_support;intro raw _
  have fixed := ProbOracleComp.runWith_map_state (OAEPRelayExposure.relay p (OAEPRightExposure.install past q raw))
    K (fun s => (raw,s)) (fun _ _ => rfl) P empty
  simpa [obs,PMF.map_comp,Function.comp_def,OAEPRelayExposure.replay] using congrArg (PMF.map obs) fixed.symm

theorem present {α : Type} (p : Params) (past : ROM.State) (q : Word) (fit : q.length≤p.maxInput)
    (P : Script α) (z : α × ROM.State) (hz : z∈(OAEPRelayExposure.replay p past P).support) :
    q∈z.2.publicLog → ((z.2.table++past.table).lookup q).isSome := by
  let ok := fun s : ROM.State => q∈s.publicLog → ((s.table++past.table).lookup q).isSome
  apply ProbOracleComp.runWith_invariant (OAEPRelayExposure.relay p past) ok _ P empty (by simp [ok,empty]) z.1 z.2 hz
  intro i s hs a v hv
  change (a,v)∈(handler p past (true,i.2) s).support at hv
  unfold handler at hv
  split at hv
  · split at hv
    · rename_i ans old
      obtain e := (PMF.mem_support_pure_iff ..).mp hv
      cases e
      by_cases eq : i.2=q
      · change (s.table++past.table).lookup i.2=some a at old
        intro _;simpa [eq,record] using congrArg Option.isSome old
      · simpa [ok,record,Ne.symm eq] using hs
    · obtain ⟨y,_,e⟩ := (PMF.mem_support_map_iff ..).mp hv
      cases e
      by_cases eq : i.2=q
      · simp [ok,record,program,eq,List.lookup];exact ⟨a,Or.inl (Or.inl rfl)⟩
      · simpa [ok,record,program,List.lookup,beq_eq_false_iff_ne.mpr (Ne.symm eq),Ne.symm eq] using hs
  · rename_i tooLong
    obtain e := (PMF.mem_support_pure_iff ..).mp hv
    cases e
    have ne : q≠i.2 := by rintro eq;exact tooLong (eq ▸ fit)
    simpa [ok,record,ne] using hs

/-- On a right-mask hit the ordinary final cache itself supplies the raw
answer. This transfer uses no planted entries in the simulator run. -/
theorem hit {α : Type} (p : Params) (past : ROM.State) (q : Word) (fit : q.length≤p.maxInput)
    (fresh : past.table.lookup q=none) (P : Script α) (E : Word → α → List Word → Prop) :
    (∑' raw,uniformWord p.outLen raw *
      (OAEPRelayExposure.replay p (OAEPRightExposure.install past q raw) P).toOuterMeasure
        {z | q∈z.2.publicLog ∧ E raw z.1 z.2.publicLog}) =
    (OAEPRelayExposure.replay p past P).toOuterMeasure
      {z | q∈z.2.publicLog ∧ E (((z.2.table++past.table).lookup q).getD []) z.1 z.2.publicLog} := by
  classical
  let S : Set (Word × α × List Word) := {z | q∈z.2.2 ∧ E z.1 z.2.1 z.2.2}
  have law := congrArg (fun μ : PMF (Word × α × List Word) => μ.toOuterMeasure S) (replay p past q fit fresh P)
  simp only [PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_map_apply] at law
  let L := OAEPRelayExposure.replay p past P
  apply law.symm.trans
  rw [PMF.toOuterMeasure_apply]
  apply tsum_congr;intro z
  by_cases mem : z∈L.support
  · by_cases asked : q∈z.2.publicLog
    · obtain ⟨raw,old⟩ := Option.isSome_iff_exists.mp (present p past q fit P z mem asked)
      simp [S,Set.indicator,value,old,asked,PMF.toOuterMeasure_pure_apply]
    · simp [S,Set.indicator,asked,Set.preimage]
  · simp [show L z=0 from (PMF.apply_eq_zero_iff ..).mpr mem,L,Set.indicator]
end Foundations.OAEPDeferredMask
