import Definitions.Def_Foundations_FSSharedDispatcher
import Definitions.Def_Foundations_FSSharedSpace
import Definitions.Def_Foundations_ROMStatefulDriver

/-! The complete adaptive simulated experiment with a single private tape state.
Its only relation-specific extra input is a native admission checker. -/
namespace Foundations.FSSharedExecution
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FSSharedRoutes FSSharedDispatcher FSSharedSpace
open ROMStatefulDriver
abbrev silent (z : Fin 0 × Word) : StateT Unit PMF Word := z.1.elim0
noncomputable def tape (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (n : ℕ) :=
  FSMixedWidthProof.sample (I.machine Alg.simulate) n p.chalLen
def room (D T : ℕ) := 2*(3+T*D+T)+2
noncomputable def rawPlan (pw : Word) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (h : ROM.Params) (n T : ℕ) : Plan 2 0 := fun j =>
  let M := tape p I n
  let B := room (stride T n M.time) T
  if j=0 then localM (proofPort pw C M B).M else localM (publicPort h T B).M
noncomputable abbrev plan (R : Relation) (p : SigmaProtocol.Params) := rawPlan (SigmaProtocol.paramsWord R p) p
noncomputable def simulator (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (h : ROM.Params) (n : ℕ) (A : Machine 2) :=
  ROMStatefulDriver.machine (plan R p I C h n A.time) A 0 (state empty)

variable {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (h : ROM.Params) (n T : ℕ)
private theorem tagSize (hc : Admission R C T) (time : C.time≤n) (q : Word) (hq : q.length≤T)
    (x : R.X) (y : R.Y) (eq : request R q=some (x,y)) : (R.encY y).length≤n := by
  have mem : true::R.encY y ∈ (C.run q).support := by simp [hc q hq,tag,eq]
  have hl := (MLoop.length_le_time_of_mem_run _ _ _ mem).trans time
  simp at hl;omega
private theorem step (hc : Admission R C T) (ct : C.time≤n) (pw : (SigmaProtocol.paramsWord R p).length≤n)
    (hh : p.chalLen≤n) (q : Query) (s : ROM.State) (hq : q.2.length≤T) (i : ℕ) (hi : i≤T)
    (good : Good (stride T n (tape p I n).time) i s) :
    host (plan R p I C h n T) 0 silent q (state s,())=(handler R p I h true q s).map (fun r => (r.1,state r.2,())) := by
  let B := room (stride T n (tape p I n).time) T
  have fit : (encodeTuple [state s,q.2]).length≤B := by
    have hs := good.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) 3)
    simp [GGM.length_encodeTuple',B,room];omega
  unfold host plan rawPlan
  by_cases z : q.1=0
  · simp only [z,ite_true,localM,OPRFOneMorePairResult.effect]
    change (((proofPort (SigmaProtocol.paramsWord R p) C (FSMixedWidthProof.sample (I.machine Alg.simulate) n p.chalLen) B).M.run _).map OPRFOneMorePairResult.read |>.map _) = _
    rw [proof_law p I C n B T hc q.2 s ct hq pw hh fit,PMF.map_comp,PMF.map_comp]
    have eq : handler R p I ⟨0,0⟩ true (0,q.2) s=handler R p I h true q s := by simp [handler,z]
    rw [eq]
    apply congrArg (fun f => (handler R p I h true q s).map f)
    funext r
    simp [Function.comp_def,view,OPRFOneMorePairResult.reads]
  · simp only [z,ite_false,localM,OPRFOneMorePairResult.effect]
    rw [public_law h T B q.2 s fit (good.1.trans hi),PMF.map_comp,PMF.map_comp]
    simp only [handler,z,ite_false]
    apply congrArg (fun f => (ROM.hash h true q.2 s).map f)
    funext r
    simp [Function.comp_def,view,OPRFOneMorePairResult.reads]

private theorem interp {α : Type} (hc : Admission R C T) (ct : C.time≤n) (pw : (SigmaProtocol.paramsWord R p).length≤n)
    (hh : p.chalLen≤n) (wh : h.outLen≤n) (P : Split.Prog Query Word α) {k : ℕ} (budget : P.IsQueryBounded k)
    (lim : P.QueriesSatisfy fun q => q.2.length≤T) (i : ℕ) (hi : i+k≤T)
    (s : ROM.State) (ok : Good (stride T n (tape p I n).time) i s) :
    ProbOracleComp.runWith (host (plan R p I C h n T) 0 silent) P (state s,()) =
      (ProbOracleComp.runWith (handler R p I h true) P s).map (fun r => (r.1,state r.2,())) := by
  induction budget generalizing i s with
  | pure => simp [ProbOracleComp.runWith_pure]
  | liftBind op k _ _ ih =>
    obtain ⟨head,tail⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp lim
    cases op with
    | inl u =>
      change ProbOracleComp.runWith _ (.liftBind (.inl u) k) _=(ProbOracleComp.runWith _ (.liftBind (.inl u) k) _).map _
      rw [Split.runWith_liftBind_inl,Split.runWith_liftBind_inl,PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun a => ih a (tail a) i hi s ok)
    | inr q =>
      let U : Split.Prog Query Word α := .liftBind (.inr q) k
      change ProbOracleComp.runWith _ U _=(ProbOracleComp.runWith _ U _).map _
      dsimp only [U]
      rw [Split.runWith_liftBind_inr,Split.runWith_liftBind_inr,PMF.map_bind,
        step p I C h n T hc ct pw hh q s head i (by omega) ok,PMF.bind_map]
      apply Probability.PMF.bind_congr_on_support
      intro r hr
      exact ih r.1 (tail r.1) (i+1) (by simp at hi;omega) r.2
        (growth p I h T n pw hh wh q s i head (tagSize C n T hc ct q.2 head) ok r hr)

theorem complete {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (h : ROM.Params) (n : ℕ) (A : Machine 2) (w : Word)
    (hc : Admission R C A.time) (ct : C.time≤n) (pw : (SigmaProtocol.paramsWord R p).length≤n)
    (hh : p.chalLen≤n) (wh : h.outLen≤n) :
    (simulator R p I C h n A).run w=(A.runWith (handler R p I h true) w empty).map Prod.fst := by
  rw [Machine.run_eq_runWith _ silent w (),simulator,ROMStatefulDriver.run]
  obtain ⟨count,lim⟩ := Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time w
  rw [Machine.runWith,interp p I C h n A.time hc ct pw hh wh _ count lim 0 (by omega) empty (initial _)]
  simp [PMF.map_comp,Function.comp_def,Machine.runWith]

end Foundations.FSSharedExecution
