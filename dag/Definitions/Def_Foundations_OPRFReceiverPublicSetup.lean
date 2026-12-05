import Definitions.Def_Foundations_OPRFReceiverMachineCost
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
namespace Foundations.OPRFReceiverWidthCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GQCost MerkleBounds ShamirRoot
open RSAHashStages RSAHashWires OPRFReceiverAssembly OPRFReceiverSetup OPRFReceiverArithmetic
open OPRFReceiverMachineCost
def size (i : Inputs) := i.k+i.w+i.bits+i.L
abbrev B := Poly size

/-! # Public-width costs for OPRF receiver initialization -/

theorem compose {M N : Inputs → Machine}
    (a : B (fun i => (M i).cost)) (b : B (fun i => (N i).cost)) :
    B (fun i => ((M i).andThenLin (N i)).cost) :=
  (((const 500000).mul a).mul b).of_le fun i => Machine.cost_andThenLin_le_mul (M i) (N i)

theorem routingBound (n : Inputs → ℕ) (ks : Inputs → List ℕ) (e : Inputs → Expr)
    (hn : B n) (he : B (fun i => width (n i) (ks i) (e i))) :
    B (fun i => (routeN (n i) (ks i) (e i)).M.cost) :=
  (wire hn he).of_le (fun i => Stage.cost (routeN (n i) (ks i) (e i)))

theorem stageM (a : Inputs → Stage) (h : B (fun i => (a i).bound)) :
    B (fun i => (a i).M.cost) := h.of_le (fun i => Stage.cost (a i))

private theorem draw (ww : B Inputs.w) (wb : B Inputs.bits) (m : Inputs → ℕ) : B (fun i => (SubsetSumCoinTape.machine i.w (m i) i.bits).cost) := by
    refine Poly.of_le (g:=fun i => SubsetSumCoinTape.budget i.w i.bits) ?_ (fun i => SubsetSumCoinTape.cost i.w (m i) i.bits)
    unfold SubsetSumCoinTape.budget SubsetSumCoinTape.count DHM.clockOf
    with_reducible repeat' first | assumption | exact const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

private theorem inc (ww : B Inputs.w) : B (fun i => (incr i.w).cost) := by
    refine Poly.of_le (g:=fun i => (GGMHM.KM+6*3^42*65*241)*(i.w+(1+(1+(10*i.w+14+1)))+2)^2) ?_ ?_
    · with_reducible repeat' first | assumption | exact const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
    · intro i
      apply (GlueP.cost_boundedM_le _ (show (incP i.w).LoopFree from ⟨trivial,trivial,CWA.lf_addP _,trivial⟩) _).trans
      simp [incP,pcount,CWA.pcount_addP]


private noncomputable def setup (k w : ℕ) (R T : Machine) :=
  seq (routeN k [] (tuple [.input]))
    (seq (save [k] (.literal []) (SigmaParallel.stage R))
      (seq (save [w,k] (.literal []) (SigmaParallel.stage T))
        (route [w,w,k] (.cat (.reg 0) (.cat (.reg 1) (.reg 2))))))

private theorem setupPoly (R T : Inputs → Machine) (wk : B Inputs.k) (ww : B Inputs.w)
    (bp : B (fun i => (R i).cost)) (dp : B (fun i => (T i).cost)) :
    B (fun i => (setup i.k i.w (R i) (T i)).M.cost) := by
  refine stageM (fun i => setup i.k i.w (R i) (T i)) ?_
  simp only [setup,ShamirRoot.seq,save,route,routeN,first,SigmaParallel.stage,Carry.onFirstFactor]
  simp [width,tuple,bytes]
  with_reducible repeat' first | assumption | exact const _ | apply Poly.add | apply Poly.mul | apply wire

theorem initPoly (wk : B Inputs.k) (ww : B Inputs.w) (wb : B Inputs.bits) :
    B (fun i => (OPRFReceiverSetup.init i.k i.w i.q i.bits).M.cost) := by
  have bp : B (fun i => (blinder i.w i.q i.bits).cost) := compose (draw ww wb (fun i => i.q-1)) (inc ww)
  have dp := draw ww wb Inputs.q
  exact setupPoly _ _ wk ww bp dp

end Foundations.OPRFReceiverWidthCost
