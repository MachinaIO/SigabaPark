import Definitions.Def_Foundations_BonehBoyenSelectiveHybrid
import Definitions.Def_Foundations_BLSArithmetic

/-! # Punctured extraction on the certified source curve
The public challenge supplies only [a]G and [b]G. The simulator constructs
both off-target private-key points by scalar multiply-and-add calls using
the known target, query identity, setup shifts and fresh randomness.
-/
namespace Foundations.BonehBoyen.PuncturedPoints
open SigabaNeo SigabaNeo.Lattices.Algo Pairing Cslib
abbrev CP := Certified.Params
abbrev F (P : CP) := ZMod P.val.q
instance prime (P : CP) : Fact P.val.q.Prime := ⟨(Params.primes_of_check P.property.1).2⟩

def pt (P : CP) (x : F P) := BLSArithmetic.point P x.val
def addMul (P : CP) (c : F P) (u acc : BasePoint) :=
  P.val.curve.smulAux (P.val.q.log2+1) u c.val acc

theorem action (P : CP) (c u v : F P) :
    addMul P c (pt P u) (pt P v)=pt P (v+c*u) := by
  let C := P.val.curve
  have h := BLSArithmetic.valid P
  letI : Fact C.p.Prime := ⟨h.1⟩
  let G := CurveOrder.gen C h
  have raw (x : F P) : pt P x=CurveModel.raw C (x.val • G) := CurveOrder.scalar_gen C h _
  rw [addMul,raw u,raw v,raw (v+c*u),CurveModel.raw_aux C h.2.1 _ _ ((ZMod.val_lt c).trans Nat.lt_log2_self),
    smul_smul,← add_nsmul]
  apply congrArg (CurveModel.raw C)
  rw [nsmul_eq_nsmul_iff_modEq,CurveOrder.order]
  change (v.val+c.val*u.val)%P.val.q=(v+c*u).val%P.val.q
  simp [ZMod.val_add,ZMod.val_mul,Nat.add_mod_mod]

theorem clock (P : CP) (c u v : F P) :
    (CurveScalar.machine P.val.curve P.val.q.log2).M.cost ≤ CurveScalar.bound P.val.curve P.val.q.log2 ∧
    (CurveScalar.machine P.val.curve P.val.q.log2).M.run
      (encodeTuple [toBits (P.val.q.log2+1) c.val,P.val.g1 u.val,P.val.g1 v.val]) =
      PMF.pure (P.val.g1 (v+c*u).val) := by
  have h := BLSArithmetic.valid P
  refine ⟨CurveScalar.machine_cost ..,?_⟩
  exact (CurveScalar.run P.val.curve h.2.1 h.2.2.2.1 _ c.val (pt P u) (pt P v)
    ((ZMod.val_lt c).trans Nat.lt_log2_self) (BLSArithmetic.point_reduced P _) (BLSArithmetic.point_reduced P _)).trans
    (congrArg (fun x => PMF.pure (P.val.curve.encPoint x)) (action P c u v))

def key (P : CP) (A B : BasePoint) (target j κ δ t : F P) : BasePoint × BasePoint :=
  let d := j-target
  (addMul P (-κ/d) B (addMul P (d*t) A (pt P (δ+κ*t))),
   addMul P (-1/d) B (pt P t))

theorem key_law (P : CP) (a b target j κ δ t : F P) :
    key P (pt P a) (pt P b) target j κ δ t =
      Prod.map (pt P) (pt P) (SelectiveHybrid.keyAnswer true a b target κ δ j t) := by
  simp only [key,action]
  dsimp [SelectiveHybrid.keyAnswer,puncturedKey]
  apply Prod.ext <;> apply congrArg (pt P) <;> ring

theorem honest_key (P : CP) (a b target j κ δ : F P) (hj : j≠target) :
    (Probability.PMF.uniformOfFintype (F P)).map (key P (pt P a) (pt P b) target j κ δ) =
      ((Probability.PMF.uniformOfFintype (F P)).map
        (SelectiveHybrid.keyAnswer false a b target (κ-a*target) (δ+a*b) j)).map
        (Prod.map (pt P) (pt P)) := by
  rw [← SelectiveHybrid.key_law a b target κ δ j hj,PMF.map_comp]
  congr 1
  funext t
  exact key_law P a b target j κ δ t

end Foundations.BonehBoyen.PuncturedPoints
