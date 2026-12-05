import Definitions.Def_Foundations_OAEPJournalExposure

/-! Publish every raw query made by a trapdoor-free scripted simulator.
Its adaptive client receives the same replies. The public relay's fresh
query set carries the exact joint exposure event, including internal calls. -/
namespace Foundations.OAEPRelayExposure
open SigabaNeo Cslib ROM OAEPJournalInterpreter OAEPChallengeReadHit OAEPJournalExposure
open scoped ENNReal
def reads (s : ROM.State) := (s.publicLog++s.schemeLog).toFinset
def rep (s : ROM.State) := (s.table,reads s)
def publicRep (s : ROM.State) := (s.table,s.publicLog.toFinset)
noncomputable def kernel (p : Params) (past : ROM.State) (q : Raw) (st : Table × Finset Word) :=
  let x := q.2
  let seen := insert x st.2
  if x.length≤p.maxInput then
    match (st.1++past.table).lookup x with
    | some y => PMF.pure (y,st.1,seen)
    | none => (uniformWord p.outLen).map fun y => (y,(x,y)::st.1,seen)
  else PMF.pure ([],st.1,seen)

theorem step (p : Params) (past : ROM.State) (q : Raw) (s : ROM.State) :
    (handler p past q s).map (fun z => (z.1,rep z.2))=kernel p past q (rep s) := by
  obtain ⟨tag,x⟩ := q
  cases tag <;> by_cases len : x.length≤p.maxInput <;> cases h : (s.table++past.table).lookup x <;>
    simp [handler,rep,attach,kernel,reads,record,program,len,h,PMF.map_comp,Function.comp_def,
      Finset.union_insert,Finset.insert_union]

noncomputable def relay (p : Params) (past : ROM.State) (q : Raw) := handler p past (true,q.2)

theorem step_public (p : Params) (past : ROM.State) (q : Raw) (s : ROM.State) :
    (relay p past q s).map (fun z => (z.1,publicRep z.2))=kernel p past q (publicRep s) := by
  obtain ⟨tag,x⟩ := q
  by_cases len : x.length≤p.maxInput <;> cases h : (s.table++past.table).lookup x <;>
    simp [relay,handler,publicRep,attach,kernel,record,program,len,h,PMF.map_comp,Function.comp_def]

noncomputable def replay {α : Type} (p : Params) (past : ROM.State) (P : Script α) :=
  ProbOracleComp.runWith (relay p past) P empty

theorem journal {α : Type} (p : Params) (past : ROM.State) (P : Script α) :
    (OAEPRightExposure.run p past P).map (fun z => (z.1,rep z.2))=
      (replay p past P).map (fun z => (z.1,publicRep z.2)) := by
  exact (ProbOracleComp.runWith_map_state _ _ rep (step p past) P empty).trans
    (ProbOracleComp.runWith_map_state _ _ publicRep (step_public p past) P empty).symm

def exposed (plus : Bool) (m r v : Word) (log : Finset Word) :=
  r∈log.image (parse plus m) ∧ OAEPRightExposure.right plus v∈log

theorem event {α : Type} (p : Params) (past : ROM.State) (P : Script α) (plus : Bool) (m r v : Word) :
    (OAEPRightExposure.run p past P).toOuterMeasure
      {z | r∈candidates plus m z.2 ∧ hit {OAEPRightExposure.right plus v} z.2} =
    (replay p past P).toOuterMeasure {z | exposed plus m r v z.2.publicLog.toFinset} := by
  let E : Set (α × Table × Finset Word) := {z | exposed plus m r v z.2.2}
  have h := congrArg (fun μ : PMF (α × Table × Finset Word) => μ.toOuterMeasure E) (journal p past P)
  simp only [PMF.toOuterMeasure_map_apply] at h
  convert h using 2
  · ext z
    simp [E,rep,reads,exposed,hit,candidates,Set.preimage,Set.mem_setOf_eq,or_and_right,exists_or]
  · rfl

noncomputable def publicJoint {α : Type} (plus : Bool) (p : Params) (h z : ℕ) (m : Word)
    (s : ROM.State) (next : Word → Script α) :=
  ∑' v,uniformWord z v * ∑' t,uniformWord h t * ∑' raw,uniformWord p.outLen raw *
    (replay p (OAEPRightExposure.install s (OAEPRightExposure.right plus v) raw)
      (next (OAEPRightExposure.blocks plus h z t v))).toOuterMeasure
        {y | exposed plus m (OAEPRightExposure.seed h t raw) v y.2.publicLog.toFinset}

theorem public_risk {α : Type} (plus : Bool) (p : Params) (h z Q : ℕ) (m : Word)
    (s : ROM.State) (next : Word → Script α) (cap : h≤p.outLen) (hq : Budget plus p h z Q s next) :
    OAEPRetainedChallenge.risk plus p h z s next (keys plus m) ≤
      publicJoint plus p h z m s next + Q*(1/2^h:ℝ≥0∞) := by
  have eq : joint plus p h z m s next=publicJoint plus p h z m s next := by
    unfold joint publicJoint
    simp_rw [event]
  exact (compare plus p h z Q m s next cap hq).trans_eq (by rw [eq])
end Foundations.OAEPRelayExposure
