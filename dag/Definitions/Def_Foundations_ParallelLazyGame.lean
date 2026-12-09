import Definitions.Def_Foundations_ParallelCachedSession

/-! Execution of the PMAC program with the persistent cache transition used by the native evaluator. -/
namespace Foundations.ParallelLazyGame
open SigabaNeo Cslib NonceSealTape FeistelCacheKernels FeistelCacheTables
open FeistelHybridSecurity (Tables)
theorem program (n : ℕ) (F : Fin 3 → Machine) (fs : Fin 3 → W → W) (det : ∀ i q,(F i).run q=PMF.pure (fs i q))
    (j : Fin 3) (v : W → W) (P : FeistelHybridRounds.Comp W) :
    (ProbOracleComp.runWith (FeistelCacheMachine.full n F j (host v)) P (ROM.empty,())).map Prod.fst=
      (Probability.PMF.uniformOfFintype (Tables n)).bind fun t =>
        (ProbOracleComp.runWith (FeistelHybridRounds.oracle (mixed n fs j v t)) P ()).map Prod.fst := by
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
  rw [←hs,PMF.map_comp]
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
  change OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle R) P=(ProbOracleComp.runWith (FeistelHybridRounds.oracle (mixed n fs j v (Function.curry t))) P ()).map Prod.fst
  rw [eq]
  change OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle R) P =
    (ProbOracleComp.runWith (fun q => StateT.lift (R q)) P ()).map Prod.fst
  rw [un,PMF.map_comp];exact (PMF.map_id _).symm


open EncodedPRF PrefixCBCExpansion
theorem session {p L n : ℕ} [NeZero p] (address : ParallelMACGame.Idx p L → W) (v : W → W)
    (a : Tree (ParallelMACGame.Msg p L) (Block n)) :
    let game := ParallelCachedSession.session address a
    (ProbOracleComp.runWith (FeistelCacheMachine.full n (ParallelOuterCache.parts n) 1 (host v)) game (ROM.empty,())).map Prod.fst=
      (Probability.PMF.uniformOfFintype (Block n → Block n)).map fun g =>
        [(transcript (g ∘ ParallelMACGame.hash (fun z => PRF.wordFun n (v (address z)))) a).1] := by
  intro game
  rw [program n (ParallelOuterCache.parts n) (fun _ => ParallelOuterCache.normal n) (fun _ q => ParallelReplyFold.word n q) 1 v game]
  have marginal : (Probability.PMF.uniformOfFintype (Tables n)).map (fun t => t 0)=
      Probability.PMF.uniformOfFintype (Block n → Block n) := by
    rw [←Probability.PMF.pi_uniformOfFintype];exact Probability.PMF.pi_map_eval _ 0
  rw [←marginal,PMF.map_comp,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext t
  have eq : mixed n (fun _ => ParallelOuterCache.normal n) 1 v t=ParallelOuterCache.ports n (t 0) v := by
    funext i q;fin_cases i <;> rfl
  rw [eq]; dsimp only [game]; rw [ParallelCachedSession.play,PMF.pure_map];rfl
end Foundations.ParallelLazyGame
