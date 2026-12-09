import Definitions.Def_Foundations_Impl_HMAC_Bits
import Definitions.Def_Foundations_Impl_GGM_Lazy
import SigabaNeoStd.Machines.Inline.InitFix

/-! # Fixed-input and deterministic-oracle components of the HMAC reductions

The NMAC adversary used by both reductions forwards each oracle call under a
fixed virtual input. In the keyed game, a repeated accepted query returns the
same value as evaluating the deterministic keyed function again. -/

namespace Foundations.HMAC.RedInput

open SigabaNeo Cslib

theorem nmacRed (p : PrefixFreePRF.Params) (pw : List Bool) (A : Machine 1) :
    NmacRed p pw A (A.fixInput pw) := fun g => A.runWith_fixInput pw _ _ _

theorem nmacRed_cost (pw : List Bool) (A : Machine 1) :
    (A.fixInput pw).cost ≤ (pw.length + 2)*(pw.length + 3)*A.cost := by
  apply (A.cost_fixInput_le pw).trans
  apply Nat.mul_le_mul_right
  unfold fixFactor
  exact Nat.mul_le_mul_left _ (by have h : (pw.length+2).size ≤ pw.length+2 := Nat.size_le.mpr Nat.lt_two_pow_self; omega)

open Classical in
/-- Validate the raw query, then evaluate the keyed function on its blocks. -/
noncomputable def answer (p : PrefixFreePRF.Params) (f : List (List Bool) → List Bool)
    (q : List Bool) : List Bool :=
  match decodeBy PrefixFreePRF.tupleEmb q with
  | none => []
  | some xs => if PrefixFreePRF.IsInput p xs then f xs else []

def consistent (f : List (List Bool) → List Bool) (st : List (List (List Bool) × List Bool)) :=
  ∀ e ∈ st, e.2 = f e.1

private theorem vl_step (p : PrefixFreePRF.Params) (f : List (List Bool) → List Bool)
    (q : Fin 1 × List Bool) (st : List (List (List Bool) × List Bool)) (hs : consistent f st) :
    ∃ st', consistent f st' ∧
      VarPRF.vlOracle p (fun xs => PMF.pure (f xs)) q st = PMF.pure (answer p f q.2, st') := by
  classical
  unfold VarPRF.vlOracle answer
  cases hd : decodeBy PrefixFreePRF.tupleEmb q.2 with
  | none => exact ⟨st, hs, rfl⟩
  | some xs =>
    by_cases hv : PrefixFreePRF.IsInput p xs
    · simp only [if_pos hv]
      cases he : st.find? (fun e => decide (e.1 = xs)) with
      | none =>
        exact ⟨st ++ [(xs,f xs)], fun e h => by
          rcases List.mem_append.mp h with h | h
          · exact hs e h
          · obtain rfl := List.mem_singleton.mp h
            rfl, by simp⟩
      | some e =>
        have hkey : e.1 = xs := by simpa using (List.find?_some (p := fun d : List (List Bool) × List Bool => decide (d.1 = xs)) he)
        exact ⟨st, hs, by change PMF.pure (e.2,st) = _; rw [hs e (List.mem_of_find?_eq_some he), hkey]⟩
    · exact ⟨st, hs, by simp [hv]⟩

/-- Output law after erasing the consistent memoization table. -/
theorem vl_stateless (p : PrefixFreePRF.Params) (f : List (List Bool) → List Bool)
    (A : Machine 1) (pw : List Bool) :
    (A.runWith (VarPRF.vlOracle p (fun xs => PMF.pure (f xs))) pw []).map Prod.fst =
      (A.runWith (fun q (_ : Unit) => PMF.pure (answer p f q.2, ())) pw ()).map Prod.fst := by
  let O := VarPRF.vlOracle p (fun xs => PMF.pure (f xs))
  let O' := fun (q : Fin 1 × List Bool) (_ : Unit) => PMF.pure (answer p f q.2, ())
  let rel := fun (_ : List (List (List Bool) × List Bool)) => PMF.pure ()
  have H := GGM.runWith_simulation_of_invariant O O' rel (consistent f)
    (fun q st hs a st' h => by
      obtain ⟨t,ht,he⟩ := vl_step p f q st hs
      change (_,_) ∈ (VarPRF.vlOracle _ _ _ _).support at h
      rw [he, PMF.mem_support_pure_iff] at h
      exact (Prod.mk.inj h).2.symm ▸ ht)
    (fun q st hs => by
      obtain ⟨t,ht,he⟩ := vl_step p f q st hs
      simp [O,O',rel,he])
    (A.machine.runOracle A.time pw) [] (by simp [consistent])
  have H' := congrArg (PMF.map Prod.fst) H
  rw [GGM.map_fst_bind_relate] at H'
  simpa [Machine.runWith,rel,O,O'] using H'

theorem keyGame_eq (s : Setting) (pw : List Bool) (hf : List Bool → List Bool → List Bool)
    (A : Machine 1) (K : List Bool) :
    keyGame s pw hf A K =
      (A.runWith (fun q (_ : Unit) => PMF.pure
        (answer (inParams s) (NMAC.nmacFun hf s.chainLen s.fpad K) q.2, ())) pw ()).map Prod.fst :=
  vl_stateless .. 

end Foundations.HMAC.RedInput
