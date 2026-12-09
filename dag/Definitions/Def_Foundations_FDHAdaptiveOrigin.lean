import Definitions.Def_Foundations_FDHAdaptiveSlotTrace

/-! # Locating the root of an unsigned forgery in an adaptive FDH trace
If a target has no root in the initial cache and does have one at the end,
then it reached the cache through a fresh public request or was signed.
This statement includes public queries at the final verification step. -/
namespace Foundations.FDHAdaptiveOrigin
open SigabaNeo Cslib ROM FDHROM FDHAdaptiveSlot FDHAdaptiveCacheView FDHAdaptiveGuess FDHAdaptiveSlotTrace

theorem step (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word) (m : Word)
    (q : Fin 2 × Word) (s : State) (z : Word × State) (hr : z∈(simulated h allowed f q s).support) :
    (m∈s.schemeLog → m∈z.2.schemeLog) ∧
      (s.table.lookup m=none → z.2.table.lookup m≠none →
        (usable h q s ∧ q.2=m) ∨ m∈z.2.schemeLog) := by
  rw [←drawLaw] at hr
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  obtain ⟨op,w⟩ := q
  fin_cases op <;> by_cases fit : w.length≤h.maxInput <;> cases old : s.table.lookup w <;>
    cases adm : allowed w <;> by_cases eq : m=w <;>
    simp [draw,supply,isPublic,old,fit,adm,usable,record,program,List.lookup,eq,
      beq_eq_false_iff_ne] <;> grind

theorem located {α : Type} (h : ROM.Params) (allowed : Word → Bool) (f : Word → Word)
    (m : Word) (C : Client α) (s : State) (r : Row α) (hr : r∈(trace h allowed f C s).support) :
    (m∈s.schemeLog → m∈r.2.2.schemeLog) ∧
    (s.table.lookup m=none → r.2.2.table.lookup m≠none →
      some m∈r.1 ∨ m∈r.2.2.schemeLog) := by
  induction C generalizing s r with
  | pure z =>
    simp [trace] at hr
    subst r;exact ⟨id,fun miss hit => False.elim (hit miss)⟩
  | liftBind q k ih =>
    cases q with
    | inl b =>
      obtain ⟨z,_,hz⟩ := (PMF.mem_support_bind_iff ..).mp hr
      exact ih z s r hz
    | inr q =>
      obtain ⟨z,hz,mapped⟩ := (PMF.mem_support_bind_iff ..).mp hr
      obtain ⟨row,hrow,rfl⟩ := (PMF.mem_support_map_iff ..).mp mapped
      obtain ⟨keep,newRoot⟩ := step h allowed f m q s z hz
      obtain ⟨tail,fromTail⟩ := ih z.1 z.2 row hrow
      refine ⟨fun old => tail (keep old),?_⟩
      intro start final
      by_cases miss : z.2.table.lookup m=none
      · rcases fromTail miss final with mem|signed
        · exact Or.inl (List.mem_cons_of_mem _ mem)
        · exact Or.inr signed
      · rcases newRoot start miss with ⟨ok,eq⟩|signed
        · exact Or.inl (by simp [ok,eq])
        · exact Or.inr (tail signed)
end Foundations.FDHAdaptiveOrigin
