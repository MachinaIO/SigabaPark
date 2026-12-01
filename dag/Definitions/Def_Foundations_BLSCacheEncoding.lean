import Definitions.Def_Foundations_BLSCacheMachine
import Definitions.Def_Foundations_BLSGroupROM

/-! # Tape dictionary refinement for the private BLS oracle -/
namespace Foundations.BLSCacheMachine
open SigabaNeo Cslib GGM GGMHM
variable {I : Type} [DecidableEq I]

theorem lookup_wire (s : VTable) (w : W) : lookV s w = s.lookup w := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with ⟨k,v⟩
    by_cases h : k=w
    · subst k; simp [lookV]
    · simpa [lookV,h,List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm h)] using ih

def repr {V : Type} (key : I ↪ W) (enc : V → Entry) (st : List (I × V)) : VTable :=
  st.map fun a => (key a.1,enc a.2)

theorem implements {V : Type} (key : I ↪ W) (enc : V → Entry) (D : PMF V)
    (E N : ℕ) (i : I) (st : List (I × V)) (hn : st.length ≤ N)
    (hold : ∀ a ∈ repr key enc st, EntOK E a)
    (hfresh : ∀ v, EntOK E (key i,enc v)) :
    (D.bind fun v => (machine E N (room E N)).run (input (key i) (repr key enc st) (enc v))) =
      (memoize (fun _ : I => D) i st).map (fun (v,s) => output (repr key enc s) (enc v)) := by
  simp_rw [law E N _ _ _ (by simpa [repr] using hn) hold (hfresh _)]
  have ref := memoize_map key enc (fun _ : I => D) (fun _ : W => D.map enc)
    (fun _ => rfl) i st
  change (memoize (fun _ : I => D) i st).map (fun x => (enc x.1,repr key enc x.2)) =
    memoize (fun _ : W => D.map enc) (key i) (repr key enc st) at ref
  have h := congrArg (PMF.map (fun x : Entry × VTable => output x.2 x.1)) ref
  rw [PMF.map_comp] at h
  simp only [Function.comp_def] at h
  rw [h]
  cases hit : (repr key enc st).lookup (key i) <;>
    simp [step,lookup_wire,hit,memoize,Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure,PMF.map_bind,PMF.bind_map,Function.comp_def,PMF.map]
end Foundations.BLSCacheMachine
