import Definitions.Def_Foundations_IBESelectiveReplay
namespace Foundations.IBEReplayLegality
open IBESelectiveReplay
variable {I D A : Type} [DecidableEq I] {n : ℕ}
def Legal (keys : List ℕ) (target : Option ℕ) : List (Action n) → Prop
  | [] => True
  | .silent::l => Legal keys target l
  | .key j::l => target ≠ some j.val ∧ Legal (j.val::keys) target l
  | .challenge j::l => target = none ∧ j.val ∉ keys ∧ Legal keys (some j.val) l
theorem prepend (base : Base D) (tape : Fin n → D) (s s' : State I) (r : Request I)
    (w : Unit → List Bool) (op : Action n) (l : List (Action n))
    (run : step base tape s r = some (w,s',op)) (rest : Legal s'.keys s'.target l) :
    Legal s.keys s.target (op::l) := by
  by_cases hj : s.names.idxOf r.name < n
  · unfold step at run
    dsimp only at run
    rw [dif_pos hj] at run
    cases r with
    | hash i => cases run; exact rest
    | key i =>
      by_cases h : s.target = some (s.names.idxOf i) <;> simp only [Request.name,h,ite_true,ite_false] at run <;>
        cases run <;> simp_all [Legal]
    | challenge i x y =>
      simp only [Request.name] at run
      split at run <;> cases run <;> simp_all [Legal]
      rename_i denied
      exact of_decide_eq_false denied.1.2
  · simp [step,hj] at run
theorem transcript (base : Base D) (tape : Fin n → D) (client : Client I A) (s : State I)
    (a : A) (ops : List (Action n)) (run : real base tape client s=some (a,ops)) : Legal s.keys s.target ops := by
  induction client generalizing s a ops with
  | done => simp [real] at run; obtain ⟨_,rfl⟩ := run; trivial
  | ask r next ih =>
    cases e : step base tape s r with
    | none => simp [real,e] at run
    | some v =>
      obtain ⟨w,s',op⟩ := v
      cases f : real base tape (next (w ())) s' with
      | none => simp [real,e,f] at run
      | some u =>
        obtain ⟨b,l⟩ := u
        simp [real,e,f] at run
        obtain ⟨rfl,rfl⟩ := run
        exact prepend base tape s s' r w op l e (ih _ _ _ _ f)
theorem all_admissible (ops : List (Action n)) (keys : List ℕ) (target : Option ℕ)
    (j : Fin n) (h : Legal keys target ops) (ch : Action.challenge j ∈ ops) :
    target=none ∧ j.val ∉ keys ∧ ∀ op ∈ ops, admissible j op := by
  induction ops generalizing keys target with
  | nil => simp at ch
  | cons op l ih =>
    cases op with
    | silent => simpa [admissible] using ih keys target h (by simpa using ch)
    | key k =>
      obtain ⟨-,h⟩ := h
      obtain ⟨ht,hk,all⟩ := ih _ _ h (by simpa using ch)
      simp only [List.mem_cons,not_or] at hk
      exact ⟨ht,hk.2,fun op hm => (List.mem_cons.mp hm).elim (fun eq => eq ▸ fun he => hk.1 (congrArg Fin.val he.symm)) (all op)⟩
    | challenge k =>
      obtain ⟨ht,hk,h⟩ := h
      rcases List.mem_cons.mp ch with he | hm
      · cases he
        have tail (l : List (Action n)) (keys : List ℕ) (hp : Legal keys (some j.val) l) :
            ∀ op ∈ l, admissible j op := by
          induction l generalizing keys with
          | nil => simp
          | cons a l ih =>
            cases a with
            | silent => simpa [admissible] using ih keys hp
            | challenge k => have hz := hp.1; contradiction
            | key k =>
              obtain ⟨ne,hp⟩ := hp
              intro op hm
              rcases List.mem_cons.mp hm with rfl | hm
              · intro eq; cases eq; exact ne rfl
              · exact ih _ hp _ hm
        exact ⟨ht,hk,fun op hm => (List.mem_cons.mp hm).elim (fun eq => eq ▸ rfl) (tail l keys h op)⟩
      · have hz := (ih _ _ h hm).1; contradiction
end Foundations.IBEReplayLegality
