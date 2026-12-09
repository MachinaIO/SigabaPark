import Definitions.Def_Foundations_IDSessionLog
/-! # Nominate the chronological challenge of a winning public verifier slot -/
namespace Foundations.IDNominate
open SigabaNeo Cslib IDNamedFork IDNormalSlot IDNormalHost IDSessionLog
def response {h : ℕ} : Slot h → Option (W × C h × W)
  | .closed t c (some z) => some (t,c,z)
  | _ => none
def index {r h : ℕ} (v : Fin r → C h) (l : List W) (t : W) (c : C h) :=
  (List.finRange r).find? fun j => decide (l[j.val]?=some t ∧ v j=c)
def nom {r h : ℕ} (keep : W → W) (s : S r h) (v : Fin r → C h) (l : List W) :
    Option (Fin r × W × C h × W) := do
  let i ← IDRepeatedHost.winner (project keep s).2
  let a ← response (s.2 i)
  let j ← index v l a.1 a.2.1
  return (j,a)
private theorem has {r h : ℕ} (v : Fin r → C h) (l : List W) (len : l.length≤r) (t : W) (c : C h)
    (seen : Seen (List.ofFn v) l t c) : (index v l t c).isSome=true := by
  obtain ⟨j,hj,vc⟩ := seen
  have hjr : j<r := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).choose len
  let i : Fin r := ⟨j,hjr⟩
  have e : v i=c := by simpa [List.getD,hjr,i] using vc
  simp only [index,List.find?_isSome,List.any_eq_true,decide_eq_true_eq]
  exact ⟨i,by simp,hj,e⟩
private theorem found {r h : ℕ} (v : Fin r → C h) (l : List W) (t : W) (c : C h) (j : Fin r)
    (eq : index v l t c=some j) : l[j.val]?=some t ∧ v j=c := by
  simpa using (List.find?_some (p:=fun i : Fin r => decide (l[i.val]?=some t ∧ v i=c)) eq)
theorem outcome {r h : ℕ} (g : W → W → W → Prop) (keep : W → W) (s : S r h) (v : Fin r → C h)
    (l : List W) (len : l.length≤r) (all : All g (List.ofFn v) l s.2) :
    (nom keep s v l).isSome=(IDRepeatedHost.winner (project keep s).2).isSome ∧
      ∀ j t c z,nom keep s v l=some (j,t,c,z) → l[j.val]?=some t ∧ v j=c ∧ g t (List.ofFn c) z := by
  unfold nom
  cases e : IDRepeatedHost.winner (project keep s).2 with
  | none => simp
  | some i =>
    have hit := List.find?_some (p:=fun j => ((project keep s).2 j).won) e
    have a := all i
    cases st : s.2 i with
    | unused => simp [project,st,view] at hit
    | pending t c => simp [project,st,view,IDDirectBridge.after] at hit
    | closed t c z =>
      cases z with
      | none => simp [project,st,view,IDDirectBridge.after] at hit
      | some z =>
        rw [st] at a
        have ok := has v l len t c a.1
        cases ej : index v l t c with
        | none => simp [ej] at ok
        | some j =>
          have f := found v l t c j ej
          simp [st,response,ej,f,a.2 z rfl]
          rintro _ _ _ _ rfl rfl rfl rfl;exact ⟨f.1,f.2,a.2 z rfl⟩
end Foundations.IDNominate
