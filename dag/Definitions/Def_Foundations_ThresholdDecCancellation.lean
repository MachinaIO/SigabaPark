import Definitions.Def_Foundations_ThresholdDecSessions
import Definitions.Def_Foundations_ThresholdOracleProjection

/-! # Cancellation of all adaptive corrupted-target branches -/
namespace Foundations.GenericThresholdDecC.KeyAverage
open SigabaNeo Cslib Threshold
open ThresholdOracleProjection (observe adaptive)
open GenericThresholdSig (Word Key)

def retain {p : ThresholdDec.Params} (j : Fin p.n) (s : Session p) : Option (Session p) :=
  match s.1 with
  | none => some s
  | some L => if j.val+1 ∈ L.val then some s else none

theorem active_remains (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k r : ℕ) (bit : Bool) (K : Keys) (L : SetAt p) (q : Fin 3 × Word)
    (log : List (Word × Word)) (y : Word × Session p)
    (hy : y ∈ (active p b S E k r bit K L q log).support) : y.2.1=some L := by
  unfold active at hy
  dsimp only at hy
  split at hy
  · obtain rfl := (PMF.mem_support_pure_iff ..).mp hy;rfl
  · split at hy <;> split at hy
    all_goals first
      | (split at hy
         · obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy;rfl
         · obtain rfl := (PMF.mem_support_pure_iff ..).mp hy;rfl)
      | (obtain rfl := (PMF.mem_support_pure_iff ..).mp hy;rfl)

theorem corrupt_active (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (bit : Bool) (K : Keys) (L : SetAt p) (q : Fin 3 × Word)
    (log : List (Word × Word)) (bad : j.val+1 ∈ L.val) :
    active p b S E k j.val bit K L q log = active p b S E k (j.val+1) bit K L q log := by
  unfold active
  simp only [Adaptive.corrupt_reply p b S E k j L bad]

noncomputable def stop {p : ThresholdDec.Params} (j : Fin p.n)
    (O : Fin 3 × Word → StateT (Session p) PMF Word) (q : Fin 3 × Word) :
    StateT (Option (Session p)) PMF Word := fun s => match s with
  | none => PMF.pure ([],none)
  | some z => (O q z).map (fun y => (y.1,retain j y.2))

theorem corrupt_transcript (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (bit : Bool) (K : Keys) (A : Machine 3) :
    let run := fun r => A.runWith (session p b S E k r bit K) (ThresholdDec.paramsWord p) (none,[])
    (run j.val).map (observe (retain j)) = (run (j.val+1)).map (observe (retain j)) := by
  intro run
  let ref := session p b S E k j.val bit K
  let R := stop j ref
  have eq (r : ℕ) (index : r=j.val ∨ r=j.val+1) :
      (run r).map (observe (retain j)) =
        (A.runWith R (ThresholdDec.paramsWord p) (some (none,[]))).map (observe id) := by
    apply adaptive _ R (retain j) (fun _ => True) (by intros;trivial) _ _ (A.machine.runOracle A.time _) _ trivial
    · intro q y hy
      obtain rfl : y=([],none) := by simpa [R,stop] using hy
      rfl
    · intro q s _
      cases hs : s.1 with
      | none =>
        have e : session p b S E k r bit K q s=ref q s := by simp [ref,session,hs]
        rw [e];simp [R,stop,retain,hs,PMF.map_comp,Function.comp_def,observe];rfl
      | some L =>
        by_cases bad : j.val+1 ∈ L.val
        · have e : session p b S E k r bit K q s=ref q s := by
            rcases index with h|h <;> subst r
            · rfl
            · simp [session,ref,hs,corrupt_active p b S E k j bit K L q s.2 bad]
          rw [e];simp [R,stop,retain,hs,bad,PMF.map_comp,Function.comp_def,observe];rfl
        · simp only [R,stop,retain,hs,bad,ite_false,PMF.pure_map,observe,id_eq,Option.map_none]
          apply Glue.map_eq_pure_of_support
          intro y hy
          rw [session,hs] at hy
          simp [observe,retain,active_remains _ _ _ _ _ _ _ _ _ _ _ y hy,bad]
  exact (eq _ (Or.inl rfl)).trans (eq _ (Or.inr rfl)).symm

end Foundations.GenericThresholdDecC.KeyAverage
