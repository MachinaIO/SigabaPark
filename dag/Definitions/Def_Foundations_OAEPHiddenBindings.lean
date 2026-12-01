import Definitions.Def_Foundations_ROM
/-! # Adaptive coupling for hidden challenge hash bindings
The hidden map can change on each challenge. A valid public hash call
that addresses a planted entry marks the execution in both experiments.
The observed probability difference is bounded in the overlay-free game. -/
namespace Foundations.OAEPHiddenBindings
open SigabaNeo ROM Cslib

variable {σ : Type}

abbrev State (σ : Type) := (σ × ROM.State) × Bool

noncomputable def step (p : Params) (real : Bool) (hidden : σ → Word → Option Word)
    (other : Fin 2 × Word → StateT (σ × ROM.State) PMF Word)
    (q : Fin 3 × Word) (s : State σ) : PMF (Word × State σ) :=
  if h : q.1.val<2 then
    (other (⟨q.1.val,h⟩,q.2) s.1).map fun z => (z.1,z.2,s.2)
  else
    let v := if q.2.length≤p.maxInput then hidden s.1.1 q.2 else none
    (ROM.hash p true q.2 s.1.2).map fun z =>
      (if real then v.getD z.1 else z.1,(s.1.1,z.2),s.2 || v.isSome)

theorem flag (p : Params) (real : Bool) (hidden : σ → Word → Option Word)
    (other : Fin 2 × Word → StateT (σ × ROM.State) PMF Word)
    (q : Fin 3 × Word) (s : State σ) (r : Word × State σ)
    (hr : r∈(step p real hidden other q s).support) :
    r.2.2=(s.2 || (decide (2≤q.1.val ∧ q.2.length≤p.maxInput) && (hidden s.1.1 q.2).isSome)) := by
  unfold step at hr
  split at hr
  · rename_i small
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    simp [Nat.not_le.mpr small]
  · rename_i big
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    by_cases ok : q.2.length≤p.maxInput <;> simp [ok,Nat.le_of_not_gt big]

theorem coupled (p : Params) (hidden : σ → Word → Option Word)
    (other : Fin 2 × Word → StateT (σ × ROM.State) PMF Word)
    (A : Machine 3) (x : Word) (s : σ × ROM.State) :
    let h := fun b => step p b hidden other
    |(((A.runWith (h false) x (s,false)).map Prod.fst) [true]).toReal -
      (((A.runWith (h true) x (s,false)).map Prod.fst) [true]).toReal| ≤
      prob (A.runWith (h false) x (s,false)) (fun z => z.2.2=true) := by
  refine ROM.identicalUntilBad A (step p false hidden other) (step p true hidden other) (fun t => t.2=true) ?_ x (s,false)
  apply OracleComp.IdenticalUntilBad.probOracleComp
  constructor
  · intro q st _ a t ht
    by_cases small : q.1.val<2
    · simp [step,small]
    by_cases ok : q.2.length≤p.maxInput
    · cases v : hidden st.1.1 q.2 with
      | none => simp [step,small,ok,v]
      | some w =>
        have zero (b : Bool) : step p b hidden other q st (a,t)=0 := by
          apply (PMF.apply_eq_zero_iff ..).mpr
          intro hr
          apply ht
          simpa [Nat.le_of_not_gt small,ok,v] using flag p b hidden other q st (a,t) hr
        rw [zero,zero]
    · simp [step,small,ok]
  all_goals
    intro q st hs r hr
    rw [flag _ _ _ _ _ _ _ hr,hs]
    rfl
end Foundations.OAEPHiddenBindings
