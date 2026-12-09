import Definitions.Def_Foundations_FSSharedRealPort
import Definitions.Def_Foundations_FSRealSpace
import Definitions.Def_Foundations_FSSharedSpace
import Definitions.Def_Foundations_ROMStatefulDriver

/-! The complete adaptive honest experiment with a single private tape state.
Its only relation-specific extra input is a native Boolean relation checker. -/
namespace Foundations.FSRealExecution
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FSSharedRoutes FSSharedDispatcher FSSharedSpace
open ROMStatefulDriver
abbrev silent (z : Fin 0 × Word) : StateT Unit PMF Word := z.1.elim0
def room (D T : ℕ) := 2*(3+T*D+T)+2
noncomputable def rawPlan (pw : Word) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (h : ROM.Params) (n T : ℕ) : Plan 2 0 := fun j =>
  let B := room (stride T n n) T
  if j=0 then localM (FSSharedRealPort.checked pw I C h T n B).M else localM (publicPort h T B).M
noncomputable abbrev plan (R : Relation) (p : SigmaProtocol.Params) := rawPlan (SigmaProtocol.paramsWord R p) p
noncomputable def proverGame (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (h : ROM.Params) (n : ℕ) (A : Machine 2) :=
  ROMStatefulDriver.machine (plan R p I C h n A.time) A 0 (state empty)

variable {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (h : ROM.Params) (n T : ℕ)
private theorem step (hc : FSNativeAdmission.Decides R C T) (ct : T ≤ n) (cm : (I.machine Alg.commit).time ≤ n) (rs : (I.machine Alg.respond).time ≤ n) (pw : (SigmaProtocol.paramsWord R p).length ≤ n)
    (wh : h.outLen ≤ n) (q : Query) (s : ROM.State) (hq : q.2.length ≤ T) (i : ℕ) (hi : i ≤ T)
    (good : Good (stride T n n) i s) (sz : ROMHashImpl.Sized h s) :
    host (plan R p I C h n T) 0 silent q (state s,())=(handler R p I h false q s).map (fun r => (r.1,state r.2,())) := by
  let B := room (stride T n n) T
  have fit : (encodeTuple [state s,q.2]).length ≤ B := by
    have hs := good.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) 3)
    simp [GGM.length_encodeTuple',B,room];omega
  unfold host plan rawPlan
  by_cases z : q.1=0
  · simp only [z,ite_true,localM,OPRFOneMorePairResult.effect]
    change (((FSSharedRealPort.checked (SigmaProtocol.paramsWord R p) I C h T n B).M.run _).map OPRFOneMorePairResult.read |>.map _) = _
    rw [FSSharedRealPort.law p I C h T n B T q.2 s hc hq ct cm rs pw wh sz (good.1.trans hi) fit,PMF.map_comp,PMF.map_comp]
    have e : (0,q.2)=q := Prod.ext z.symm rfl
    rw [e]
    apply congrArg (fun f => (handler R p I h false q s).map f)
    funext r
    simp [Function.comp_def,view,OPRFOneMorePairResult.reads]
  · simp only [z,ite_false,localM,OPRFOneMorePairResult.effect]
    rw [public_law h T B q.2 s fit (good.1.trans hi),PMF.map_comp,PMF.map_comp]
    simp only [handler,z,ite_false]
    apply congrArg (fun f => (ROM.hash h true q.2 s).map f)
    funext r
    simp [Function.comp_def,view,OPRFOneMorePairResult.reads]

private theorem interp {α : Type} (hc : FSNativeAdmission.Decides R C T) (ct : T ≤ n) (cm : (I.machine Alg.commit).time ≤ n) (rs : (I.machine Alg.respond).time ≤ n) (pw : (SigmaProtocol.paramsWord R p).length ≤ n)
    (wh : h.outLen ≤ n) (P : Split.Prog Query Word α) {k : ℕ} (budget : P.IsQueryBounded k)
    (lim : P.QueriesSatisfy fun q => q.2.length ≤ T) (i : ℕ) (hi : i+k ≤ T)
    (s : ROM.State) (ok : Good (stride T n n) i s) (sz : ROMHashImpl.Sized h s) :
    ProbOracleComp.runWith (host (plan R p I C h n T) 0 silent) P (state s,()) =
      (ProbOracleComp.runWith (handler R p I h false) P s).map (fun r => (r.1,state r.2,())) := by
  induction budget generalizing i s with
  | pure => simp [ProbOracleComp.runWith_pure]
  | liftBind op k _ _ ih =>
    obtain ⟨head,tail⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp lim
    cases op with
    | inl u =>
      change ProbOracleComp.runWith _ (.liftBind (.inl u) k) _=(ProbOracleComp.runWith _ (.liftBind (.inl u) k) _).map _
      rw [Split.runWith_liftBind_inl,Split.runWith_liftBind_inl,PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun a => ih a (tail a) i hi s ok sz)
    | inr q =>
      let U : Split.Prog Query Word α := .liftBind (.inr q) k
      change ProbOracleComp.runWith _ U _=(ProbOracleComp.runWith _ U _).map _
      dsimp only [U]
      rw [Split.runWith_liftBind_inr,Split.runWith_liftBind_inr,PMF.map_bind,
        step p I C h n T hc ct cm rs pw wh q s head i (by omega) ok sz,PMF.bind_map]
      apply Probability.PMF.bind_congr_on_support
      intro r hr
      have sizes (x : R.X) (y : R.Y) (e : request R q.2=some (x,y)) : (R.encY y).length ≤ n := by
        have eq := FSNativeAdmission.fields q.2 x y e
        have lim : q.2.length ≤ n := head.trans ct
        rw [eq] at lim;simp [GGM.length_encodeTuple'] at lim;omega
      obtain ⟨good,vs⟩ := FSRealSpace.grow p I h T n cm wh q s i head sizes ok sz r hr
      exact ih r.1 (tail r.1) (i+1) (by simp at hi;omega) r.2 good vs

theorem complete {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (h : ROM.Params) (n : ℕ) (A : Machine 2) (w : Word)
    (hc : FSNativeAdmission.Decides R C A.time) (ct : A.time ≤ n) (cm : (I.machine Alg.commit).time ≤ n) (rs : (I.machine Alg.respond).time ≤ n) (pw : (SigmaProtocol.paramsWord R p).length ≤ n)
    (wh : h.outLen ≤ n) :
    (proverGame R p I C h n A).run w=(A.runWith (handler R p I h false) w empty).map Prod.fst := by
  rw [Machine.run_eq_runWith _ silent w (),proverGame,ROMStatefulDriver.run]
  obtain ⟨count,lim⟩ := Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time w
  rw [Machine.runWith,interp p I C h n A.time hc ct cm rs pw wh _ count lim 0 (by omega) empty (initial _) (ROMHashImpl.sized_empty h)]
  simp [PMF.map_comp,Function.comp_def,Machine.runWith]

end Foundations.FSRealExecution
