import Definitions.Def_Foundations_FeistelCacheMachine

namespace Foundations.FeistelCacheTables
open SigabaNeo Cslib NonceSealTape FeistelCacheKernels
open FeistelHybridSecurity (Tables)
abbrev Index (n : ℕ) := Fin 3 × BitString n

def route (n : ℕ) (fs : Fin 3 → W → W) (j : Fin 3) (v : W → W) (q : Fin 3 × W) :
    ProbOracleComp (fun _ : Index n => W) W :=
  if q.1=j then pure (v q.2)
  else if q.1<j then ProbOracleComp.query (q.1,PRF.wordFun n q.2) else pure (fs q.1 q.2)

def mixed (n : ℕ) (fs : Fin 3 → W → W) (j : Fin 3) (v : W → W) (t : Tables n) (i : Fin 3) (w : W) :=
  if i=j then v w else if i<j then FeistelHybridExperiment.lift t i w else fs i w

noncomputable def host (v : W → W) (q : Fin 1 × W) (s : Unit) := PMF.pure (v q.2,s)

theorem eager (n : ℕ) (F : Fin 3 → Machine) (fs : Fin 3 → W → W) (det : ∀ i q,(F i).run q=PMF.pure (fs i q))
    (j : Fin 3) (v : W → W) (hv : ∀ q : W,(v q).length≤n) (A : Machine 3) (x : W) :
    ((FeistelCacheMachine.machine n F j A).runWith (host v) x ()).map Prod.fst =
      (Probability.PMF.uniformOfFintype (Tables n)).bind fun t =>
        (A.runWith (FeistelHybridRounds.oracle (mixed n fs j v t)) x ()).map Prod.fst := by
  let P := A.machine.runOracle A.time x
  let tr := route n fs j v
  let H := fun k : Index n => ROM.hash (h n) true (FeistelCacheWire.code n k)
  let O := fun q => ProbOracleComp.runWith H (tr q)
  have lazy := ROM.lazy_eq_eager (h n) (FeistelCacheWire.code n) (by
    intro k;rcases k with ⟨j,b⟩;simp [h,FeistelCacheWire.code,FeistelCacheWire.tag,PRF.funWord]) true (ProbOracleComp.simulate tr P)
  rw [ProbOracleComp.runWith_simulate] at lazy
  have rel (q : Fin 3 × W) (s : ROM.State) :
      (O q s).map (fun z => (z.1,z.2,())) = FeistelCacheMachine.full n F j (host v) q (s,()) := by
    by_cases e : q.1=j <;> by_cases l : q.1<j <;>
      simp [O,H,tr,route,FeistelCacheMachine.full,e,l,host,det,ProbOracleComp.runWith_pure,ProbOracleComp.runWith_query,addr,PMF.map_comp,Function.comp_def]
  have hs := ProbOracleComp.runWith_map_state O (FeistelCacheMachine.full n F j (host v)) (fun s => (s,())) rel P ROM.empty
  rw [FeistelCacheMachine.run n F j A (host v) (by intro q s z hz;rw [host,PMF.mem_support_pure_iff] at hz;subst z;exact hv q),
    FeistelCacheMachine.uncap,Machine.runWith,←hs,PMF.map_comp,PMF.map_comp]
  change (ProbOracleComp.runWith O P ROM.empty).map Prod.fst=_
  rw [show (ProbOracleComp.runWith O P ROM.empty).map Prod.fst=_ from lazy,Probability.PMF.pi_uniformOfFintype]
  rw [← Probability.PMF.uniformOfFintype_map_equiv (Equiv.curry (Fin 3) (BitString n) (BitString n)),PMF.bind_map]
  congr 1
  funext t
  rw [ProbOracleComp.interpret_simulate]
  have step (q : Fin 3 × W) :
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun k : Index n => PMF.pure (List.ofFn (t k))) (tr q)=
      PMF.pure (mixed n fs j v (Function.curry t) q.1 q.2) := by
    by_cases e : q.1=j <;> by_cases l : q.1<j <;> simp [tr,route,mixed,e,l,FeistelHybridExperiment.lift,PRF.funWord,Function.curry] <;> rfl
  simp_rw [step]
  let R := fun q : Fin 3 × W => PMF.pure (mixed n fs j v (Function.curry t) q.1 q.2)
  have un := ProbOracleComp.runWith_lift R P ()
  have eq : FeistelHybridRounds.oracle (mixed n fs j v (Function.curry t))=(fun q => (StateT.lift (R q) : StateT Unit PMF W)) := by
    funext q u;simp [R,FeistelHybridRounds.oracle,StateT.lift,Functor.map]
  change OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle R) P=(A.runWith (FeistelHybridRounds.oracle (mixed n fs j v (Function.curry t))) x ()).map Prod.fst
  rw [eq]
  change OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle R) P =
    (ProbOracleComp.runWith (fun q => StateT.lift (R q)) P ()).map Prod.fst
  rw [un,PMF.map_comp];exact (PMF.map_id _).symm

end Foundations.FeistelCacheTables
