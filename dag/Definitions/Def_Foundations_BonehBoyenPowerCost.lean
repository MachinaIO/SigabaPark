import Definitions.Def_Foundations_BonehBoyenSigningSetup
import Definitions.Def_Foundations_GQCost

/-! Uniform work and description bounds for polynomial initialization.
The round count enters the loop clock, while its degree in the scalar
evaluator bound is independent of the number of public powers. -/
namespace Foundations.BonehBoyen.PowerCost
open SigabaNeo Cslib PuncturedPoints RSAHashStages RSAHashWires ShamirRoot MerkleBounds
open PowerAccumulator
structure Input where
  P : CP
  n : ℕ
noncomputable def size (i : Input) :=
  i.n+sw i.P+pw i.P+(CurveScalar.machine i.P.val.curve i.P.val.q.log2).bound
abbrev B := Poly size
private theorem minP {f g : Input → ℕ} (h : B f) : B (fun i => min (f i) (g i)) := h.of_le fun _ => Nat.min_le_left ..
private theorem subP {f g : Input → ℕ} (h : B f) : B (fun i => f i-g i) := h.of_le fun _ => Nat.sub_le ..
private theorem repeatP (S : Input → Stage) (L K : Input → ℕ) (hs : B (fun i => (S i).bound))
    (hl : B L) (hk : B K) : B (fun i => (CurveRepeat.repeatStage (S i) (L i) (K i)).bound) := by
  let R := fun i => CurveRepeat.keep (L i)
  let Q := fun i => CurveRepeat.unwrap (L i)
  have b : B (fun i => bytes [L i]) := by
    simp only [bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have r : B (fun i => (R i).M.cost) :=
    (GQCost.wire b b).of_le fun i => (R i).cost
  have q : B (fun i => (Q i).M.cost) :=
    (GQCost.wire b hl).of_le fun i => (Q i).cost
  have lc := ((MerkleBounds.const GGMHM.KL).mul (((((((MerkleBounds.const 2).mul hl).add (MerkleBounds.const 1)).add hk).add r).add q).add (MerkleBounds.const 1) |>.pow 8)).of_le
    (fun i => GGMHM.loopC_le (R i).M (Q i).M (2*L i+1) (K i))
  exact lc.mul (hs.pow 6)

theorem uniform : ∃ K d : ℕ,∀ i : Input,(PowerAccumulator.machine i.P i.n).bound≤K*(size i+1)^d := by
  change B _
  have hn : B Input.n := linear (by intro i;unfold size;omega)
  have hp : B (fun i => pw i.P) := linear (by intro i;unfold size;omega)
  have hw : B (fun i => sw i.P) := linear (by intro i;unfold size;omega)
  have hc : B (fun i => (CurveScalar.machine i.P.val.curve i.P.val.q.log2).bound) := linear (by intro i;unfold size;omega)
  let ks := fun i : Input => sizes i.P (i.n+1)
  have capacity : B (fun i => bytes (ks i)) := by
    simp only [ks,sizes,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have round : B (fun i => (stepM i.P (i.n+1)).bound) := by
    apply GQCost.sqStage (GQCost.sv _ _ _ capacity ?_ hc) (GQCost.rt _ _ ?_ ?_)
    all_goals
      simp only [ks,sizes,args,rotate,saveArgs,bytes,width,tuple,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
        List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply minP | apply subP | apply Poly.add | apply Poly.mul
  exact GQCost.sqStage (repeatP _ _ _ round capacity (hn.add (MerkleBounds.const 1))) (GQCost.rt ks _ capacity hp)
end Foundations.BonehBoyen.PowerCost
