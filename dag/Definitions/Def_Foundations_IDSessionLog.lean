import Definitions.Def_Foundations_IDFreshBudget
/-! # Provenance of a winning verifier slot
The commitment and challenge in each occupied slot occur together at a
chronological query position. A winning slot retains an accepted response. -/
namespace Foundations.IDSessionLog
open SigabaNeo Cslib IDNamedFork IDNormalSlot IDNormalHost IDSingleChallenge IDNormalQueries
def Seen {h : ℕ} (v : List (C h)) (log : List W) (t : W) (c : C h) : Prop :=
  ∃ j,log[j]?=some t ∧ v.getD j (fun _ => false)=c
def Valid {h : ℕ} (good : W → W → W → Prop) (v : List (C h)) (log : List W) : Slot h → Prop
  | .unused => True
  | .pending t c => Seen v log t c
  | .closed t c z => Seen v log t c ∧ ∀ a,z=some a → good t (List.ofFn c) a
def All {r h : ℕ} (good : W → W → W → Prop) (v : List (C h)) (log : List W) (ss : Fin r → Slot h) :=
  ∀ i,Valid good v log (ss i)
private theorem append {h : ℕ} (v : List (C h)) (l : List W) (t w : W) (c : C h) (a : Seen v l t c) :
    Seen v (l++[w]) t c := by
  obtain ⟨j,hj,z⟩ := a
  exact ⟨j,by rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hj).choose),hj],z⟩
private theorem opened {r h : ℕ} (g : W → W → W → Prop) (v : List (C h)) (l : List W) (ss : Fin r → Slot h)
    (H : All g v l ss) (i : Fin r) (w : W) :
    All g v (l++[w]) (Function.update ss i (.pending w ((v.drop l.length).headD (fun _ => false)))) := by
  intro j
  by_cases e : j=i
  · subst j;rw [Function.update_self]
    exact ⟨l.length,by simp,by simp [List.getD,List.headD_eq_head?_getD]⟩
  · rw [Function.update_of_ne e]
    have a := H j
    cases eq : ss j with
    | unused => trivial
    | pending t c => rw [eq] at a;exact append v l t w c a
    | closed t c z => have b : Valid g v l (.closed t c z) := eq ▸ a;exact ⟨append v l t w c b.1,b.2⟩
private theorem finished {r h : ℕ} (g : W → W → W → Prop) (v : List (C h)) (l : List W) (ss : Fin r → Slot h)
    (H : All g v l ss) (i : Fin r) (w : W) : All g v l (Function.update ss i (finish g (ss i) w).2) := by
  intro j
  by_cases e : j=i
  · subst j;rw [Function.update_self]
    have a := H i
    cases v' : ss i with
    | unused => trivial
    | closed t c z => rw [v'] at a;exact a
    | pending t c =>
      rw [v'] at a
      have seen : Seen v l t c := a
      cases z : SchnorrID.finZ w with
      | none => simpa [finish,z,Valid] using seen
      | some val => classical
                    by_cases ok : g t (List.ofFn c) val <;> simp [finish,z,ok,Valid,seen]
  · simpa [Function.update_of_ne e] using H j
theorem history {r h : ℕ} (A : Machine 4) (x bits : W) (ts : List W) (good : W → W → W → Prop)
    (v : List (C h)) :
    let out := OracleComp.runWithAnswers (fun _ => false) (IDSingleChallenge.program (r:=r) A x bits ts good) v
    All good v out.2 out.1.2.1.2 := by
  let invariant := fun (s : S r h × List W) (l : List W) => All good v l s.1.2
  apply OracleComp.runWithAnswers_run_interpret_invariant (invariant:=invariant) (queries:=[])
  · rintro q ⟨⟨b,ss⟩,ts⟩ log H
    change All good v log ss at H
    simp only [lowerStep,StateT.run,OracleComp.withSampleList,IDNormalQueries.step]
    split
    · split <;> change All good v (log++[]) ss <;> simpa using H
    · split
      · simpa [OracleComp.interpret_pure,invariant,OracleComp.runWithAnswersState] using H
      · cases b
        · simpa [OracleComp.interpret_pure,invariant,OracleComp.runWithAnswersState] using H
        · simp only [ite_true,Bool.true_eq]
          cases v' : IDRepeatedHost.readSlot (r:=r) q.2 with
          | none => simpa [OracleComp.interpret_pure,invariant,OracleComp.runWithAnswersState] using H
          | some pair =>
            obtain ⟨i,w⟩ := pair
            dsimp only
            split
            · cases st : ss i with
              | unused =>
                exact opened good v log ss H i w
              | pending t c => simpa [OracleComp.interpret_pure,OracleComp.runWithAnswersState,invariant] using H
              | closed t c z => simpa [OracleComp.interpret_pure,OracleComp.runWithAnswersState,invariant] using H
            · simpa [OracleComp.interpret_pure,OracleComp.runWithAnswersState,invariant] using finished good v log ss H i w
  · intro i;trivial
end Foundations.IDSessionLog
