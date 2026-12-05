import Definitions.Def_Foundations_OPRFReceiverPublicSetup
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
namespace Foundations.OPRFReceiverWidthCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GQCost MerkleBounds ShamirRoot
open RSAHashStages RSAHashWires OPRFReceiverAssembly OPRFReceiverSetup OPRFReceiverArithmetic
open OPRFReceiverMachineCost
private theorem phaseParts (A U : Inputs → Stage) (wk : B Inputs.k) (ww : B Inputs.w)
    (b : B fun i => (A i).M.cost) (u : B fun i => (U i).M.cost) :
    B (fun i => (ShamirRoot.seq (route [i.w,2*i.w+i.k] (nonceArg i.w i.g)) (A i)).M.cost) ∧
    B (fun i => (ShamirRoot.seq (save [i.w,2*i.w+i.k] (nonceArg i.w i.u) (U i))
      (route [i.w,i.w,2*i.w+i.k] (tuple [.drop (2*i.w) (.reg 2),.reg 0]))).M.cost) := by
  let ks := fun i : Inputs => [i.w,2*i.w+i.k]
  have bb : B (fun i => bytes (ks i)) := by
    simp [ks,bytes]
    with_reducible repeat' first | assumption | exact const _ | apply Poly.add | apply Poly.mul
  have arg (m : Inputs → ℕ) : B (fun i => width (bytes (ks i)) (ks i) (nonceArg i.w (m i))) := by
    refine Poly.of_le (g:=fun i => 4*(2*i.w+1)) ((const 4).mul (((const 2).mul ww).add (const 1))) ?_
    intro i; simp [ks,nonceArg,tuple,width,lit,OPRFRegisterPower.num];omega
  have post : B (fun i => (save (ks i) (nonceArg i.w i.u) (SigmaParallel.stage (U i).M)).M.cost) :=
    stageM (fun i => save (ks i) (nonceArg i.w i.u) (SigmaParallel.stage (U i).M)) (sv ks _ (fun i => SigmaParallel.stage (U i).M) bb (arg Inputs.u) u)
  let ns := fun i : Inputs => [i.w,i.w,2*i.w+i.k]
  let packet := fun i : Inputs => tuple [.drop (2*i.w) (.reg 2),.reg 0]
  have nn : B (fun i => bytes (ns i)) := by
    simp [ns,bytes]
    with_reducible repeat' first | assumption | exact const _ | apply Poly.add | apply Poly.mul
  have output : B (fun i => width (bytes (ns i)) (ns i) (packet i)) := by
    simp [ns,packet,width,tuple]
    with_reducible repeat' first | assumption | exact const _ | apply Poly.add | apply Poly.mul
  exact ⟨compose (routingBound _ ks _ bb (arg Inputs.g)) b,compose post (routingBound _ ns packet nn output)⟩

/-! # Uniform public-width cost of the assembled OPRF receiver -/

private theorem phasesPoly (wk : B Inputs.k) (ww : B Inputs.w) :
    let F := fun i : Inputs => processors i.k i.w i.p i.q i.g i.u
    B (fun i => (F i 0).cost) ∧ B (fun i => (F i 1).cost) := by
  intro F
  obtain ⟨C,e,h⟩ := OPRFReceiverArithmetic.uniform
  have sum : B (fun i => (blind i.w i.p).M.cost+(unblind i.w i.p i.q).M.cost) :=
    ((const C).mul ((ww.add (const 1)).pow e)).of_le (fun i => h i.w i.p i.q)
  have b : B (fun i => (blind i.w i.p).M.cost) := sum.of_le (fun i => Nat.le_add_right _ _)
  have u : B (fun i => (unblind i.w i.p i.q).M.cost) := sum.of_le (fun i => Nat.le_add_left _ _)
  exact phaseParts (fun i => blind i.w i.p) (fun i => unblind i.w i.p i.q) wk ww b u

theorem uniformWidth : ∃ K d : ℕ,∀ i : Inputs,
    (OPRFReceiverAssembly.machine i.k i.w i.p i.q i.g i.u i.bits i.L).cost ≤ K*(size i+1)^d := by
  have wk : B Inputs.k := linear (by intro i;unfold size;omega)
  have ww : B Inputs.w := linear (by intro i;unfold size;omega)
  have wb : B Inputs.bits := linear (by intro i;unfold size;omega)
  have wl : B Inputs.L := linear (by intro i;unfold size;omega)
  have initP := initPoly wk ww wb
  obtain ⟨b,u⟩ := phasesPoly wk ww
  have lens : B (fun i => 2*i.w+i.k) := ((const 2).mul ww).add wk
  have pick : B (fun i => (pickup i.k i.w).M.cost) :=
    routingBound _ (fun _ => []) (fun i => .drop (2*i.w) .input) lens (lens.of_le fun _ => Nat.sub_le ..)
  have allParts : B components := (((((initP.add b).add u).add pick).add wk).add ww).add wl
  obtain ⟨C,e,h⟩ := total
  exact ((const C).mul ((allParts.add (const 1)).pow e)).of_le h

end Foundations.OPRFReceiverWidthCost
