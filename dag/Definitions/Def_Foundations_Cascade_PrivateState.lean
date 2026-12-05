import Definitions.Def_Foundations_Cascade_CacheGrowth

/-! # Starting the cascade simulator with a blank private tape

The first query samples both hybrid indices. The simulator keeps these indices
and both tables on subsequent calls. Sampling on the first query has the same
output law as sampling before the adversary starts, including for a machine
that makes no queries.
-/
namespace Foundations.Cascade.PrivateState
open SigabaNeo Cslib LazyChildren LazySim

abbrev Q := Fin 1 × Word

section
variable {I S : Type} (D : PMF I) (init : S) (O : I → Q → StateT S PMF Word)

noncomputable def start : Option (I × S) → PMF (I × S)
  | none => D.map (·,init)
  | some st => PMF.pure st

noncomputable def visit (q : Q) (st : I × S) :=
  (O st.1 q st.2).map fun y => (y.1,(st.1,y.2))

noncomputable def handler (q : Q) (saved : Option (I × S)) :=
  (start D init saved).bind fun st => (visit O q st).map fun y => (y.1,some y.2)

theorem saved_output (A : Machine 1) (pw : Word) :
    (A.runWith (handler D init O) pw none).map Prod.fst =
      D.bind fun i => (A.runWith (O i) pw init).map Prod.fst := by
  have step (q : Q) (s : Option (I × S)) :
      (handler D init O q s).bind (fun z => (start D init z.2).map (z.1,·)) =
        (start D init s).bind (visit O q) := by
    simp only [handler,PMF.bind_bind,PMF.bind_map,Function.comp_def,start,PMF.pure_map]
    simp
  have h := GGM.runWith_simulation_of_invariant (handler D init O) (visit O) (start D init)
    (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun q s _ => step q s)
    (A.machine.runOracle A.time pw) none trivial
  have hf := congrArg (PMF.map Prod.fst) h
  rw [GGM.map_fst_bind_relate,start,PMF.bind_map,PMF.map_bind] at hf
  apply hf.trans
  apply Probability.PMF.bind_congr_on_support
  intro i _
  have hm := ProbOracleComp.runWith_map_state_of_invariant (visit O) (O i) Prod.snd
    (fun st => st.1=i) (by
      intro q st hs y st' hy
      obtain ⟨r,_,hh⟩ := (PMF.mem_support_map_iff ..).mp hy
      exact (congrArg (fun t : Word × (I × S) => t.2.1) hh).symm.trans hs) (by
      rintro q ⟨j,s⟩ (rfl : j=i)
      simp [visit,PMF.map_comp,Function.comp_def]; exact PMF.map_id _)
    (A.machine.runOracle A.time pw) (i,init) rfl
  have eq := congrArg (PMF.map Prod.fst) hm
  rw [PMF.map_comp] at eq
  exact eq

end

abbrev Private := Option ((ℕ × ℕ) × (PfTab × Nodes))

noncomputable def indices (ell t1 t2 : ℕ) : PMF (ℕ × ℕ) :=
  ((LevelSample.machine ell t1).run []).bind fun w =>
    ((LevelSample.machine (2^t2) t2).run []).map fun i => (w.length,i.length)

noncomputable def oracle (p : PRF.Params) (ell s t1 t2 : ℕ) (F : Word → Word → Word) (V : Word → Word) :
    Q → StateT Private PMF Word :=
  handler (indices ell t1 t2) ([],[]) fun j =>
    pfW (cp p ell s) (LazySim.inner p F V j.1 j.2)

theorem reduction_output (p : PRF.Params) (ell s t1 t2 : ℕ) (F : Word → Word → Word) (V : Word → Word)
    (A : Machine 1) :
    (A.runWith (oracle p ell s t1 t2 F V) (PrefixFreePRF.paramsWord (cp p ell s)) none).map Prod.fst =
      redLaw p ell s F t1 t2 A V := by
  rw [oracle,saved_output,indices,PMF.bind_bind]
  simp only [PMF.bind_map,Function.comp_def]
  exact sampled_output p ell s t1 t2 F V A

end Foundations.Cascade.PrivateState
