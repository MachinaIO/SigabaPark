import Definitions.Def_Foundations_GeneralLamportNativeHybrid

/-! One-way reduction for the actual native adversary at a fixed coordinate.
Its oracle program requests one image, independently samples a dummy table,
answers without the planted preimage and extracts the ranked signature word.
Summing these inverter probabilities bounds the ideal-table forgery event. -/
namespace Foundations.GeneralLamport.Native.Inversion
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Position Hybrid
open scoped ENNReal

noncomputable def planted (a : Config) (A : Machine 1) (j : Idx a) (y : W) (t : Hybrid.Table a) : ProbComp W :=
  let xs := words a t
  let ys := Function.update (a.f ∘ xs) j y
  (fun r => post a j r.1) <$> ((A.machine.runOracle A.time
    (encodeTuple [Signature.paramsWord a.q,encodeTuple (List.ofFn ys)])).runState
    (handler a (withheld a xs j))).run []

noncomputable def inverter (a : Config) (A : Machine 1) (j : Idx a) :
    ProbOracleComp (fun _ : Fin 1 × W => W) W :=
  ProbOracleComp.query (spec := fun _ : Fin 1 × W => W) (0,[true]) >>= fun y =>
    ProbOracleComp.sample (ProbComp.uniform (Hybrid.Table a) >>= planted a A j y)

def win (a : Config) (y x : W) := decide (x.length=a.p.outLen ∧ a.f x=y)
def judge (a : Config) (r : W × Option W) := r.2.any (fun y => win a y r.1)
noncomputable def game (a : Config) (A : Machine 1) (j : Idx a) : PMF Bool :=
  (ProbOracleComp.runWith (IterOneWay.iowOracle (Lamport.owParams a.level a.p.outLen) a.g)
    (inverter a A j) none).map (judge a)

noncomputable def sim (a : Config) (A : Machine 1) (j : Idx a) (xs : Idx a → W) :=
  let ys := a.f ∘ xs
  (play a A ys (withheld a xs j)).map fun r => win a (ys j) (post a j r.1)

theorem planted_eval (a : Config) (A : Machine 1) (j : Idx a) (y : W) (t : Hybrid.Table a) :
    ProbComp.eval (planted a A j y t)=
      (play a A (Function.update (a.f ∘ words a t) j y) (withheld a (words a t) j)).map
        (fun r => post a j r.1) := by
  simp only [planted,ProbComp.eval_map,ProbOracleComp.eval_runState,handler_eval];rfl

theorem challenge (a : Config) : IterOneWay.iowOracle (Lamport.owParams a.level a.p.outLen) a.g (0,[true]) none =
    (Probability.PMF.uniformOfFintype (Bits a)).map fun x => (a.f (PRF.funWord x),some (a.f (PRF.funWord x))) := by
  have h : IterOneWay.IsIndex (Lamport.owParams a.level a.p.outLen) [true] := by
    simp [IterOneWay.IsIndex,unary,Lamport.owParams]
  simp only [IterOneWay.iowOracle,h,ite_true,List.length_singleton,IterOneWay.iter_one]
  change (((Probability.PMF.uniformOfFintype (Bits a)).map PRF.funWord).bind _).map _=_
  rw [PMF.bind_map,PMF.map_bind,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro x _
  change ((IterOneWay.eval _ a.g (PRF.funWord x)).map _) = _
  rw [a.computes (PRF.funWord x) (PRF.funWord_length x),PMF.pure_map];rfl

theorem exchange (a : Config) (A : Machine 1) (j : Idx a) (t : Hybrid.Table a) (x : Bits a) :
    (ProbComp.eval (planted a A j (a.f (PRF.funWord x)) t)).map (win a (a.f (PRF.funWord x))) =
      sim a A j (words a (Function.update t j x)) := by
  have h : words a (Function.update t j x)=Function.update (words a t) j (PRF.funWord x) := by
    funext i;by_cases he : i=j <;> simp [words,Function.comp_def,Function.update_apply,he]
  have hp : a.f ∘ Function.update (words a t) j (PRF.funWord x)=
      Function.update (a.f ∘ words a t) j (a.f (PRF.funWord x)) := by
    funext i;by_cases he : i=j <;> simp [Function.comp_def,Function.update_apply,he]
  rw [planted_eval,PMF.map_comp,sim,h,hp,unseen]
  simp [Function.comp_def]

theorem game_eq (a : Config) (A : Machine 1) (j : Idx a) : game a A j =
    (Probability.PMF.uniformOfFintype (Hybrid.Table a)).bind fun t => sim a A j (words a t) := by
  rw [game,inverter,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,challenge,
    PMF.bind_map,PMF.map_bind]
  simp only [Function.comp_apply,ProbOracleComp.runWith_sample,ProbComp.eval_bind,ProbComp.eval_uniform,
    PMF.map_comp,PMF.map_bind]
  rw [PMF.bind_comm]
  refine Eq.trans ?_ (Probability.PMF.uniformOfFintype_bind_bind_adaptiveUpdate (fun _ : Hybrid.Table a => j)
    (fun _ _ => rfl) (fun t => sim a A j (words a t)))
  congr 1;funext t;congr 1;funext x
  exact exchange a A j t x

theorem sim_apply (a : Config) (A : Machine 1) (j : Idx a) (xs : Idx a → W) :
    sim a A j xs true=(play a A (a.f ∘ xs) (withheld a xs j)).toOuterMeasure
      {r | (post a j r.1).length=a.p.outLen ∧ a.f (post a j r.1)=a.f (xs j)} := by
  rw [← PMF.toOuterMeasure_apply_singleton,sim,PMF.toOuterMeasure_map_apply]
  congr 1;ext r;simp [win]

theorem bound (a : Config) (A : Machine 1) : ideal a A true ≤ ∑ j : Idx a,game a A j true := by
  classical
  simp only [ideal,game_eq,PMF.bind_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  apply tsum_le_tsum
  intro t
  dsimp only
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ zero_le
  simpa only [sim_apply, Function.comp_apply] using position_bound a A (words a t)

end Foundations.GeneralLamport.Native.Inversion
