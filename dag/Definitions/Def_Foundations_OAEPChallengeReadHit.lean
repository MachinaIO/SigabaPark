import Definitions.Def_Foundations_OAEPJournalInterpreter
import Definitions.Def_Foundations_SAEPChallengeCoupling
import Definitions.Def_Foundations_OAEPPlusMaskRisk

/-! Removing planted hash bindings after a challenge in an adaptive
continuation. Both private and public hash reads count toward the hit
event. Reads before the challenge remain in a separate initial history. -/
namespace Foundations.OAEPChallengeReadHit
open SigabaNeo Cslib ROM OAEPJournalInterpreter

def attach (past delta : ROM.State) : ROM.State :=
  ⟨delta.table++past.table,delta.schemeLog++past.schemeLog,delta.publicLog++past.publicLog⟩

noncomputable def handler (p : ROM.Params) (past : ROM.State) (q : Raw) (s : ROM.State) :=
  if q.2.length≤p.maxInput then
    match (attach past s).table.lookup q.2 with
    | some y => PMF.pure (y,record q.1 s q.2)
    | none => (uniformWord p.outLen).map fun y => (y,program (record q.1 s q.2) q.2 y)
  else PMF.pure ([],record q.1 s q.2)

theorem represent (p : ROM.Params) (past : ROM.State) (q : Raw) (s : ROM.State) :
    (handler p past q s).map (fun z => (z.1,attach past z.2))=hash p q.1 q.2 (attach past s) := by
  rcases q with ⟨tag,x⟩
  by_cases len : x.length≤p.maxInput
  · cases h : (attach past s).table.lookup x with
    | none =>
      rw [hash_fresh _ _ _ _ len h]
      simp only [handler,len,ite_true,h,PMF.map_comp]
      cases tag <;> rfl
    | some y =>
      rw [hash_hit _ _ _ _ _ len h]
      simp only [handler,len,ite_true,h,PMF.pure_map]
      cases tag <;> rfl
  · simp only [handler,ROM.hash,len,ite_false,PMF.pure_map]
    cases tag <;> rfl

def hit (targets : Set Word) (s : ROM.State) :=
  ∃ x∈targets,x∈s.publicLog ∨ x∈s.schemeLog

private theorem logs (p : ROM.Params) (past : ROM.State) (q : Raw) (s : ROM.State)
    (z : Word × ROM.State) (hz : z∈(handler p past q s).support) (x : Word) :
    (x∈z.2.publicLog ∨ x∈z.2.schemeLog) ↔ x=q.2 ∨ x∈s.publicLog ∨ x∈s.schemeLog := by
  unfold handler at hz
  split at hz
  · split at hz
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
      cases q with | mk tag v => cases tag <;> simp [record] <;> tauto
    · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      cases q with | mk tag v => cases tag <;> simp [program,record] <;> tauto
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
    cases q with | mk tag v => cases tag <;> simp [record] <;> tauto

theorem agree (p : ROM.Params) (s t : ROM.State) (targets : Set Word)
    (same : ∀ x,x∉targets → s.table.lookup x=t.table.lookup x) :
    ProbOracleComp.IdenticalUntilBad (handler p s) (handler p t) (hit targets) := by
  apply OracleComp.IdenticalUntilBad.probOracleComp
  constructor
  · intro q st _ a u good
    by_cases bad : q.2∈targets
    · have zero (past : ROM.State) : handler p past q st (a,u)=0 := by
        apply (PMF.apply_eq_zero_iff ..).mpr;intro hu
        exact good ⟨q.2,bad,(logs p past q st (a,u) hu q.2).mpr (Or.inl rfl)⟩
      rw [zero,zero]
    · simp [handler,attach,List.lookup_append,same q.2 bad]
  all_goals
    rintro q st ⟨x,hx,old⟩ z hz
    exact ⟨x,hx,(logs p _ q st z hz x).mpr (Or.inr old)⟩

theorem output {α : Type} (p : ROM.Params) (s : ROM.State) (P : Script α) :
    (lazyRun p P s).map Prod.fst =
      (ProbOracleComp.runWith (handler p s) P empty).map Prod.fst := by
  have sim := ProbOracleComp.runWith_map_state (handler p s) (fun q : Raw => hash p q.1 q.2)
    (attach s) (represent p s) P empty
  have eq := congrArg (PMF.map Prod.fst) sim
  simpa [attach,empty,PMF.map_comp,lazyRun,Function.comp_def] using eq.symm

theorem difference {α : Type} (p : ROM.Params) (s t : ROM.State) (targets : Set Word)
    (same : ∀ x,x∉targets → s.table.lookup x=t.table.lookup x)
    (P : Script α) (a : α) :
    |(((lazyRun p P s).map Prod.fst) a).toReal-(((lazyRun p P t).map Prod.fst) a).toReal| ≤
      prob (ProbOracleComp.runWith (handler p s) P empty) (fun z => hit targets z.2) := by
  rw [output p s,output p t]
  exact (agree p s t targets same).abs_sub_le P empty (fun r => PMF.pure r.1) a

theorem saep {α : Type} (w : OAEPPlusROM.Widths) (m r tag mask : Word) (st : ROM.State)
    (P : Script α) (a : α) :
    let planted := OAEPPlusFreshChallenge.put false false r mask
      (OAEPPlusFreshChallenge.put false true (m++r) tag st)
    let targets : Set Word := {false::false::r,false::true::(m++r)}
    |(((lazyRun (OAEPPlusROM.params w) P st).map Prod.fst) a).toReal-
      (((lazyRun (OAEPPlusROM.params w) P planted).map Prod.fst) a).toReal| ≤
      prob (ProbOracleComp.runWith (handler (OAEPPlusROM.params w) st) P empty)
        (fun z => hit targets z.2) := by
  intro planted targets
  apply difference
  intro x hx
  simp only [targets,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hx
  simp [planted,OAEPPlusFreshChallenge.put,record,program,List.lookup,beq_eq_false_iff_ne.mpr hx.1,
    beq_eq_false_iff_ne.mpr hx.2]
/-- Retain the right-mask binding and remove only the guarded seed mask. -/
theorem guarded {α : Type} (p : ROM.Params) (r v mask raw : Word) (st : ROM.State)
    (P : Script α) (a : α) :
    let keep := OAEPMaskRisk.put true v raw st
    let planted := OAEPMaskRisk.put true v raw (OAEPMaskRisk.put false r mask st)
    |(((lazyRun p P keep).map Prod.fst) a).toReal-(((lazyRun p P planted).map Prod.fst) a).toReal| ≤
      prob (ProbOracleComp.runWith (handler p keep) P empty) (fun z => hit {false::r} z.2) := by
  intro keep planted
  apply difference
  intro x hx
  change x≠false::r at hx
  simp [keep,planted,OAEPMaskRisk.put,record,program,List.lookup,beq_eq_false_iff_ne.mpr hx]

/-- With the right-mask binding retained, an OAEP+ continuation must
read the seed mask or the challenge checksum to observe the change. -/
theorem plus {α : Type} (w : OAEPPlusROM.Widths) (r m s mask tag raw : Word) (st : ROM.State)
    (P : Script α) (a : α) :
    let p := OAEPPlusROM.params w
    let keep := OAEPMaskRisk.put true (false::s) raw st
    let planted := OAEPMaskRisk.put true (false::s) raw
      (OAEPPlusFreshChallenge.put false true (r++m) tag (OAEPPlusFreshChallenge.put false false r mask st))
    let targets : Set Word := {false::false::r,false::true::(r++m)}
    |(((lazyRun p P keep).map Prod.fst) a).toReal-(((lazyRun p P planted).map Prod.fst) a).toReal| ≤
      prob (ProbOracleComp.runWith (handler p keep) P empty) (fun z => hit targets z.2) := by
  intro p keep planted targets
  apply difference
  intro x hx
  simp only [targets,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hx
  simp [keep,planted,OAEPPlusFreshChallenge.put,OAEPMaskRisk.put,record,program,List.lookup,
    beq_eq_false_iff_ne.mpr hx.1,beq_eq_false_iff_ne.mpr hx.2]

open Cslib.Interactive Cslib.Probability
open scoped ENNReal

theorem events {α : Type} (p : ROM.Params) (s t : ROM.State) (targets : Set Word)
    (same : ∀ x,x∉targets → s.table.lookup x=t.table.lookup x) (P : Script α) :
    CloseTo ((lazyRun p P t).map Prod.fst) ((lazyRun p P s).map Prod.fst)
      ((ProbOracleComp.runWith (handler p s) P empty).toOuterMeasure {z | hit targets z.2}) := by
  classical
  intro event
  rw [output p t,output p s]
  let a := agree p s t targets same
  have h := a.symm.bind_apply_le P empty (fun z => PMF.pure (decide (z.1∈event))) true
  rw [←a.bad_eq P empty] at h
  have mass (past : ROM.State) :
      ((ProbOracleComp.runWith (handler p past) P empty).map Prod.fst).toOuterMeasure event =
        ((ProbOracleComp.runWith (handler p past) P empty).bind
          (fun z => PMF.pure (decide (z.1∈event)))) true := by
    rw [PMF.toOuterMeasure_map_apply]
    simp only [PMF.toOuterMeasure_apply,PMF.bind_apply,
      PMF.pure_apply,Set.mem_preimage]
    apply tsum_congr;intro x
    by_cases h : x.1∈event <;> simp [Set.indicator,Set.mem_preimage,h]
  rw [mass,mass]
  exact h

noncomputable def coins (w : OAEPPlusROM.Widths) :=
  (uniformWord w.seed).bind fun r => (uniformWord (OAEPPlusROM.params w).outLen).bind fun t =>
    (uniformWord (OAEPPlusROM.params w).outLen).map fun g => (r,t,g)

def padded (w : OAEPPlusROM.Widths) (m : Word) (c : Word × Word × Word) :=
  OTP.xorWord (m++c.2.1.take w.tag) (c.2.2.take (w.msg+w.tag))++c.1
def plant (m : Word) (c : Word × Word × Word) (st : ROM.State) :=
  OAEPPlusFreshChallenge.put false false c.1 c.2.2
    (OAEPPlusFreshChallenge.put false true (m++c.1) c.2.1 st)

theorem uniform_padding (w : OAEPPlusROM.Widths) (m : Word) (hm : m.length=w.msg) :
    (coins w).map (padded w m)=uniformWord (w.msg+w.tag+w.seed) := by
  let raw := uniformWord (OAEPPlusROM.params w).outLen
  let n := w.msg+w.tag
  have proj : raw.map (List.take n)=uniformWord n := BitString.uniformList_take (by simp [n,OAEPPlusROM.params])
  have row (r t : Word) (ht : t.length=(OAEPPlusROM.params w).outLen) :
      raw.map (fun g => padded w m (r,t,g))=(uniformWord n).map (·++r) := by
    have len : (m++t.take w.tag).length=n := by simp [ht,hm,n,OAEPPlusROM.params]
    have shift := OAEPFreshChallenge.shift n (m++t.take w.tag) len
    rw [←shift,←proj,PMF.map_comp,PMF.map_comp]
    rfl
  have collapse (r : Word) : (raw.bind fun t => raw.map (fun g => padded w m (r,t,g))) =
      (uniformWord n).map (·++r) := by
    apply (Probability.PMF.bind_congr_on_support raw _ (fun _ => (uniformWord n).map (·++r)) ?_).trans (PMF.bind_const ..)
    intro t ht;exact row r t (BitString.length_of_mem_support_uniformList ht)
  simp only [coins,PMF.map_bind,PMF.map_comp,Function.comp_def]
  change ((uniformWord w.seed).bind fun r => raw.bind fun t => raw.map (fun g => padded w m (r,t,g)))=_
  simp only [collapse]
  rw [show uniformWord (w.msg+w.tag+w.seed)=(uniformWord n).bind (fun u => (uniformWord w.seed).map (u++·)) from
    BitString.uniformList_add ..]
  exact PMF.bind_comm _ _ _

theorem saep_challenge {α : Type} (w : OAEPPlusROM.Widths) (m : Word) (hm : m.length=w.msg)
    (st : ROM.State) (next : Word → Script α) :
    let p := OAEPPlusROM.params w
    let real := (uniformWord w.seed).bind fun r =>
      (OAEPPlusROM.saepPad w m r st).bind fun z => (lazyRun p (next z.1) z.2).map Prod.fst
    let ideal := (coins w).bind fun c => (lazyRun p (next (padded w m c)) st).map Prod.fst
    CloseTo real ideal (st.table.length*(1/2^w.seed:ℝ≥0∞) +
      ∑' c,coins w c*(ProbOracleComp.runWith (handler p st) (next (padded w m c)) empty).toOuterMeasure
        {z | hit {false::false::c.1,false::true::(m++c.1)} z.2}) := by
  intro p real ideal
  let run := fun z : Word × ROM.State => (lazyRun p (next z.1) z.2).map Prod.fst
  have h := SAEPChallengeCoupling.adaptive w m st hm run
  apply h.trans
  change CloseTo _ ((coins w).bind _) _
  have eq : ((uniformWord w.seed).bind fun r => (SAEPChallengeCoupling.fresh w m r st).bind run) =
      (coins w).bind fun c => run (padded w m c,plant m c st) := by
    simp [coins,padded,plant,SAEPChallengeCoupling.fresh,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  rw [eq]
  apply CloseTo.bind_right_tsum
  intro c _
  apply events
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hx
  simp [plant,OAEPPlusFreshChallenge.put,program,record,List.lookup,beq_eq_false_iff_ne.mpr hx.1,
    beq_eq_false_iff_ne.mpr hx.2]
end Foundations.OAEPChallengeReadHit
