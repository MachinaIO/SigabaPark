import Definitions.Def_Foundations_PRFOutputBlocksReduction
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-! # Fixed-schedule PRP/PRF switching
The statistical term counts the public scheduled queries. It is independent
of the time spent constructing the challenge or running the distinguisher. -/
set_option backward.isDefEq.respectTransparency false
namespace Foundations.DeterministicCounter.Switch
open SigabaNeo Cslib PRFOutputBlocks PRFOutputBlocks.Reduction

def readAll {n : ℕ} (xs : List (BitString n)) : OracleComp (fun _ : BitString n => BitString n) (List (BitString n)) :=
  xs.mapM OracleComp.query

theorem query_bound {n : ℕ} (xs : List (BitString n)) : (readAll xs).IsQueryBounded xs.length := by
  simpa [readAll] using (OracleComp.IsCostBounded.mapM (cost := fun _ => 1) (n := 1)
    (spec := fun _ : BitString n => BitString n) (inputs := xs)
    (fun x _ => OracleComp.IsCostBounded.query x))

theorem interpreted {n : ℕ} (f : BitString n → BitString n) (xs : List (BitString n)) :
    OracleComp.interpret (fun x => PMF.pure (f x)) (readAll xs) = PMF.pure (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [readAll,List.mapM_cons,OracleComp.interpret_bind,OracleComp.interpret_query,
      OracleComp.interpret_pure,PMF.pure_bind, List.map_cons] at *
    rw [ih]
    simp [pure_bind]

theorem word_law (v k n t : ℕ) (e : Fin t ↪ BitString n) (f : BitString n → BitString n) :
    collect (PRPSwitch.prfParams v k n) (PRF.applyFun f) (points e) =
      PMF.pure (((List.ofFn e).map f).map PRF.funWord).flatten := by
  rw [fixed_collect (PRPSwitch.prfParams v k n) f (points e) (by
    intro x h;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h;exact PRF.funWord_length _)]
  simp [points,List.map_ofFn,Function.comp_def,PRF.wordFun_funWord]

noncomputable def view (s v k n t : ℕ) (e : Fin t ↪ BitString n) (A : Machine)
    (law : PMF (PRFOutputBlocks.Word → PMF PRFOutputBlocks.Word)) : PMF (List Bool) :=
  oracleView s (PRPSwitch.prfParams v k n) t e A law

theorem switched (s v k n t : ℕ) (e : Fin t ↪ BitString n) (A : Machine) :
    |((view s v k n t e A (PRPSwitch.permLaw n)) [true]).toReal -
      ((view s v k n t e A (PRPSwitch.funLaw n)) [true]).toReal| ≤ (t.choose 2 : ℝ)/2^n := by
  let xs : List (BitString n) := List.ofFn e
  let next := fun (ys : List (BitString n)) => A.run
    (PRG.challengeWord (params s (PRPSwitch.prfParams v k n) t) (ys.map PRF.funWord).flatten)
  have hs := RandomPermutation.abs_sub_uniformPerm_uniformFunc_le (query_bound xs) next [true]
  have he (f : BitString n → BitString n) :
      collect (PRPSwitch.prfParams v k n) (PRF.applyFun f) (points e) =
      PMF.pure ((xs.map f).map PRF.funWord).flatten := word_law .. 
  simp only [view,oracleView,queries_run,PRPSwitch.permLaw,PRPSwitch.funLaw,PMF.bind_map,
    Function.comp_def,PRPSwitch.prfParams] at ⊢
  simp only [PRPSwitch.prfParams] at he
  have hperm (f : BlockCipher.Perms n) : BlockCipher.applyPerm f = PRF.applyFun (⇑f) := rfl
  have hv (f : BitString n → BitString n) :
      ProbOracleComp.runWith (PRF.evalOracle n (PRF.applyFun f)) (queries (points e)) () =
      PMF.pure (((xs.map f).map PRF.funWord).flatten,()) := by
    have h := queries_run (PRPSwitch.prfParams v k n) (PRF.applyFun f) (points e)
    simpa only [PRPSwitch.prfParams,he,PMF.pure_map] using h
  simp only [hperm,hv,PMF.pure_bind]
  simpa [interpreted,PMF.bind_bind,PMF.pure_bind,xs,next,div_eq_mul_inv,BlockCipher.Perms,PRPSwitch.prfParams,BitString] using hs

theorem game_view (s v k n t : ℕ) (e : Fin t ↪ BitString n) (A : Machine)
    (law : PMF (PRFOutputBlocks.Word → PMF PRFOutputBlocks.Word))
    (hl : ∀ g ∈ law.support, good (PRPSwitch.prfParams v k n) g) (input : List Bool) :
    outputsOne (PRPSwitch.game n law (red s (PRPSwitch.prfParams v k n) t e A) input) =
      ((view s v k n t e A law) [true]).toReal := by
  rw [← PRPSwitch.outputsOne_map]
  congr 1
  simp only [PRPSwitch.game,view,oracleView,queries_run,PMF.bind_map,PMF.map_bind,Function.comp_def]
  apply Probability.PMF.bind_congr_on_support
  intro g hg
  simpa only [PRPSwitch.prfParams,PMF.map_bind] using machine_run s (PRPSwitch.prfParams v k n) t e A g (hl g hg) input

theorem block_bound (s v w k n t : ℕ) (e : Fin t ↪ BitString n) (A : Machine) (E : Impl BlockCipher.sig)
    (hc : BlockCipher.Correct (PRPSwitch.bcParams w k n) E) :
    let p := PRPSwitch.prfParams v k n
    let b := PRPSwitch.bcParams w k n
    let f := PRPSwitch.prfImpl w v k n E
    let g := Generator.impl s p f t e
    let B := red s p t e A
    |A.acceptProb (PRG.realInstance (params s p t) g) - A.acceptProb (PRG.idealInstance (params s p t))| ≤
      |outputsOne (BlockCipher.bcExp b (BlockCipher.realPerm b E) B) -
       outputsOne (BlockCipher.bcExp b (BlockCipher.idealPerm b) B)| + (t.choose 2 : ℝ)/2^n := by
  dsimp only
  let p := PRPSwitch.prfParams v k n
  let b := PRPSwitch.bcParams w k n
  let f := PRPSwitch.prfImpl w v k n E
  let B := red s p t e A
  obtain ⟨he,_,hf,_⟩ := PRPSwitch.blockCipher_prf v w k n E hc
  have gg := PRPSwitch.game_real_congr n b p E f rfl rfl he B (BlockCipher.paramsWord b)
  have hreal := game_view s v k n t e A (PRF.realFun p f) (by
    intro g hg x hx y hy
    obtain ⟨key,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
    exact (hf key x (BitString.length_of_mem_support_uniformList hk) hx y hy).le) (BlockCipher.paramsWord b)
  rw [gg] at hreal
  have hperm := game_view s v k n t e A (PRPSwitch.permLaw n) (PRPSwitch.shortFun_perm n) (BlockCipher.paramsWord b)
  obtain ⟨hr,hi⟩ := exact_views s p f t e A
  rw [← Generator.real_instance s p f t e] at hr
  change |A.acceptProb (PRG.realInstance _ (Generator.impl s p f t e)) - A.acceptProb (PRG.idealInstance _)| ≤
    |outputsOne (PRPSwitch.game n (BlockCipher.realPerm b E) B _) -
     outputsOne (PRPSwitch.game n (PRPSwitch.permLaw n) B _)| + _
  rw [hreal,hperm]
  unfold Machine.acceptProb
  rw [← hr,← hi]
  apply (abs_sub_le _ ((view s v k n t e A (PRPSwitch.permLaw n)) [true]).toReal _).trans
  exact add_le_add_right (switched s v k n t e A) _

end Foundations.DeterministicCounter.Switch
