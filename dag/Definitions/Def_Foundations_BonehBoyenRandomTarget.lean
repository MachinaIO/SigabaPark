import Definitions.Def_Foundations_BonehBoyenPuncturedPoints
import CslibFrontier.Probability.Uniform

/-! # Delaying the random DBDH target through an adaptive IBE interaction
The ideal DBDH experiment reserves one independent uniform target at setup.
Puncturing adds a state-dependent offset when the adversary challenges.
A fresh uniform target at the accepted challenge has the same full run law.
-/
namespace Foundations.BonehBoyen.RandomTarget
open SigabaNeo Cslib
variable {F S : Type} [Field F] [Fintype F] [DecidableEq F]
abbrev Port := Fin 3 × Word
inductive Action (F S : Type) where
  | reply (word : Word) (next : S)
  | challenge (offset : F) (finish : F → PMF Word) (next : S)

noncomputable def reserve (s : S × Bool) : PMF (S × Option F) :=
  if s.2 then PMF.pure (s.1,none) else
    (Probability.PMF.uniformOfFintype F).map (fun z => (s.1,some z))

noncomputable def delayed (s : S × Bool) : Action F S → PMF (Word × S × Bool)
  | .reply w next => PMF.pure (w,next,s.2)
  | .challenge _ finish next => if s.2 then PMF.pure ([],s) else
      ((Probability.PMF.uniformOfFintype F).bind finish).map (fun c => (c,next,true))

noncomputable def early (s : S × Option F) : Action F S → PMF (Word × S × Option F)
  | .reply w next => PMF.pure (w,next,s.2)
  | .challenge offset finish next => match s.2 with
    | none => PMF.pure ([],s)
    | some z => (finish (z+offset)).map (fun c => (c,next,none))

theorem local_law (s : S × Bool) (act : Action F S) :
    (delayed s act).bind (fun r => (reserve r.2).map (r.1,·)) =
      (reserve s).bind (fun v => early v act) := by
  rcases s with ⟨s,d⟩
  cases act with
  | reply w next =>
    cases d <;> simp [delayed,early,reserve,PMF.map_comp,PMF.map,Function.comp_def]
  | challenge offset finish next =>
    cases d
    · have shift := Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight offset)
      have moved := congrArg (fun D : PMF F => (D.bind finish).map (fun c => (c,next,(none : Option F)))) shift
      simpa [delayed,early,reserve,PMF.bind_map,PMF.map_bind,PMF.bind_bind,PMF.map_comp,
        PMF.map,Function.comp_def] using moved.symm
    · simp [delayed,early,reserve]

noncomputable def start (plan : Port → S → PMF (Action F S)) (q : Port) (s : S × Option F) :=
  (plan q s.1).bind (early s)
noncomputable def late (plan : Port → S → PMF (Action F S)) (q : Port) (s : S × Bool) :=
  (plan q s.1).bind (delayed s)

theorem adaptive (plan : Port → S → PMF (Action F S)) (A : Machine 3) (input : Word) (s : S) :
    ((A.runWith (late plan) input (s,false)).bind
      (fun r => (reserve r.2).map (r.1,·))) =
      (Probability.PMF.uniformOfFintype F).bind (fun z => A.runWith (start plan) input (s,some z)) := by
  have step (q : Port) (s : S × Bool) :
      (late plan q s).bind (fun r => (reserve r.2).map (r.1,·)) =
        (reserve s).bind (start plan q) := by
    rw [late,PMF.bind_bind]
    simp_rw [local_law]
    rcases s with ⟨s,d⟩
    cases d
    · simp only [reserve,Bool.false_eq_true,ite_false,PMF.bind_map,Function.comp_apply,start]
      exact PMF.bind_comm _ _ _
    · simp [reserve,start]
  have eq := ProbOracleComp.runWith_simulation (late plan) (start plan) reserve step
    (A.machine.runOracle A.time input) (s,false)
  change _ = (Probability.PMF.uniformOfFintype F).bind (fun z =>
    ProbOracleComp.runWith (start plan) (A.machine.runOracle A.time input) (s,some z))
  refine eq.trans ?_
  change ((Probability.PMF.uniformOfFintype F).map (fun z => (s,some z))).bind _ = _
  rw [PMF.bind_map]
  rfl

/-- The selective simulator chooses its shifts after receiving the target.
Off-target keys are computed from the punctured master and the ciphertext
uses z+δρ. The tag is consumed at most once even for a malformed client. -/
noncomputable def selective (E : SelectiveHybrid.Encoding F) (p : IBE.Params) (bit : Bool)
    (a b ρ : F) (q : Port) (s : Option (F × F × F)) : PMF (Action F (Option (F × F × F))) :=
  match s with
  | none =>
    if q.1=IBE.selSelectOp ∧ IBE.IsId p q.2 then match E.identity q.2 with
      | none => PMF.pure (.reply [] none)
      | some i => (Probability.PMF.uniformOfFintype (F×F)).map fun (κ,δ) =>
          .reply (E.vk a (κ-a*i) (δ+a*b)) (some (i,κ,δ))
    else PMF.pure (.reply [] none)
  | some (i,κ,δ) =>
    if q.1=IBE.selKeyOp then match E.identity q.2 with
      | some j =>
        if IBE.IsId p q.2 ∧ j≠i then (Probability.PMF.uniformOfFintype F).map fun t =>
          .reply (E.key (SelectiveHybrid.keyAnswer true a b i κ δ j t)) s
        else PMF.pure (.reply [] s)
      | none => PMF.pure (.reply [] s)
    else if q.1=IBE.selEncOp then match decodeArgs 2 q.2 with
      | some [m,n] =>
        if IBE.IsMsg p m ∧ IBE.IsMsg p n ∧ m.length=n.length then
          PMF.pure (.challenge (δ*ρ) (fun z => E.encryptBody ρ (κ*ρ) z (if bit then n else m)) s)
        else PMF.pure (.reply [] s)
      | _ => PMF.pure (.reply [] s)
    else PMF.pure (.reply [] s)

theorem selective_hybrid (E : SelectiveHybrid.Encoding F) (p : IBE.Params) (bit : Bool)
    (a b ρ : F) (A : Machine 3) :
    let plan := selective E p bit a b ρ
    ((A.runWith (late plan) (IBE.paramsWord p) (none,false)).bind
      (fun r => (reserve r.2).map (r.1,·))) =
      (Probability.PMF.uniformOfFintype F).bind (fun z =>
        A.runWith (start plan) (IBE.paramsWord p) (none,some z)) := by
  exact adaptive .. 

end Foundations.BonehBoyen.RandomTarget
