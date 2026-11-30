import Definitions.Def_Foundations_MerkleForwardedLog
import CslibFrontier.Probability.PMF.Bind

/-! # Comparison of the cached and unrestricted indexed-signature games

On every successful unrestricted transcript with consistent messages at
each index, the cached forger can use the same private samples and responses.
The external signing log of the cached forger contains only issued pairs. -/
namespace Foundations.MerkleCacheGame
open Cslib MerkleSlotSimulation MerkleIndexCache
open MerkleSlotExtraction (test)
variable {I W C : Type} [DecidableEq I]
abbrev Out (I W C : Type) := Option (I × W × C)
abbrev Queries (I W : Type) := List (I × W)

def coherent (l : Queries I W) := ∀ i x y, (i,x)∈l → (i,y)∈l → x=y

def wins (verify : I → W → C → Prop) (a : Out I W C) (l : Queries I W) :=
  ∃ i w c, a=some (i,w,c) ∧ verify i w c ∧ (i,w)∉l

noncomputable def oracle (sign : I → W → C) (q : I × W) (l : Queries I W) :=
  PMF.pure (sign q.1 q.2,l++[q])

theorem extendsLog (sign : I → W → C) (A : ProbOracleComp (Indexed I W C) (Out I W C))
    (l : Queries I W) (z : Out I W C × Queries I W)
    (h : z ∈ (ProbOracleComp.runWith (oracle sign) A l).support) : l ⊆ z.2 := by
  apply ProbOracleComp.runWith_invariant (oracle sign) (fun u => l ⊆ u) _ A l (by rfl) z.1 z.2 h
  intro q u hu a u' hh
  simp [oracle] at hh
  exact hh.2 ▸ fun e he => List.mem_append_left _ (hu he)

theorem compareRuns (sign : I → W → C) (verify : I → W → C → Prop)
    (A : ProbOracleComp (Indexed I W C) (Out I W C)) (t : Cache I W C)
    (l s : Queries I W) (sub : s ⊆ l)
    (stored : ∀ i w c, t.lookup i = some (w,c) → (i,w)∈l ∧ c=sign i w) :
    ((ProbOracleComp.runWith (oracle sign) A l).map
        (test fun z => coherent z.2 ∧ wins verify z.1 z.2)) true ≤
      ((ProbOracleComp.runWith (oracle sign) (cached A t) s).map
        (test fun z => wins verify z.1.1 z.2)) true := by
  classical
  induction A using ProbOracleComp.induction generalizing t l s with
  | pure a =>
    rw [show cached (pure a) t = pure (a,t) from cached.eq_1 ..]
    simp only [ProbOracleComp.runWith_pure,PMF.pure_map]
    by_cases hw : coherent l ∧ wins verify a l
    · obtain ⟨i,w,c,ha,hv,hn⟩ := hw.2
      have hs : wins verify a s := ⟨i,w,c,ha,hv,fun he => hn (sub he)⟩
      simp [test,hw,hs]
    · simp [test,hw,PMF.pure_apply]
  | sample_bind n k ih =>
    change _ ≤ ((ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= _) s).map _) true
    simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind]
    apply Probability.PMF.bind_apply_mono_on_support
    intro i _; exact ih i t l s sub stored
  | query_bind q k ih =>
    obtain ⟨i,w⟩ := q
    rw [show (ProbOracleComp.query (i,w) >>= k) = PFunctor.FreeM.liftBind (Sum.inr (i,w)) k from rfl,cached]
    change ((ProbOracleComp.runWith _ (ProbOracleComp.query (i,w) >>= k) l).map _) true ≤ _
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,oracle,PMF.pure_bind]
    cases hl : t.lookup i with
    | none =>
      simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,oracle,PMF.pure_bind]
      apply ih
      · intro e he; rcases List.mem_append.mp he with he|he
        · exact List.mem_append_left _ (sub he)
        · exact List.mem_append_right _ he
      · intro j x c hh
        by_cases h : j=i
        · subst j; simp at hh
          obtain ⟨rfl,rfl⟩ := hh
          simp
        · have hj : (j == i) = false := beq_eq_false_iff_ne.mpr h
          simp [List.lookup,hj] at hh
          obtain ⟨hm,hc⟩ := stored j x c hh
          exact ⟨List.mem_append_left _ hm,hc⟩
    | some v =>
      obtain ⟨u,c⟩ := v
      obtain ⟨hm,hc⟩ := stored i u c hl
      by_cases h : u=w
      · subst u; subst c
        exact ih _ t _ s (fun _ he => List.mem_append_left _ (sub he))
          (fun j x b hh => ⟨List.mem_append_left _ (stored j x b hh).1,(stored j x b hh).2⟩)
      · let μ := ProbOracleComp.runWith (oracle sign) (k (sign i w)) (l++[(i,w)])
        have zero : μ.map (test fun z => coherent z.2 ∧ wins verify z.1 z.2) = PMF.pure false := by
          rw [← PMF.map_const μ false]
          apply Probability.PMF.map_congr_on_support
          intro z hz
          have hem := extendsLog sign _ _ z hz
          have bad : ¬coherent z.2 := fun good =>
            h (good i u w (hem (List.mem_append_left _ hm)) (hem (by simp)))
          simp [test,bad]
        rw [zero]; simp

end Foundations.MerkleCacheGame
