import Definitions.Def_Foundations_BonehFranklinAdaptive
import Definitions.Def_Foundations_BLSExtraction

/-! # Unmarked extraction from a public DBDH point

The input registers contain the private hash mask and the public source
point [α]G1. The master scalar α occurs only in the proof relating the
simulator to the honest key-generation response.
-/
namespace Foundations.BonehFranklin.Extraction
open SigabaNeo SigabaNeo.Lattices.Algo Pairing ROM
abbrev CP := Certified.Params

def input (P : CP) (r : Fin P.val.q) (publicPoint : Word) :=
  encodeTuple [toBits (P.val.q.log2+1) r.val,publicPoint,P.val.curve.encPoint none]

theorem read_eq (P : CP) (w : Word) : readPoint P.val w=BLSExtraction.readPoint P w := by
  have hv (s : Word) : readLE s=val s := by
    induction s with
    | nil => rfl
    | cons b s ih => cases b <;> simp_all [readLE,val]
  cases w with
  | nil => rfl
  | cons b t => cases b <;> simp [readPoint,BLSExtraction.readPoint,hv]

theorem unmarked (P : CP) (a β r : Fin P.val.q) :
    (CurveScalar.machine P.val.curve P.val.q.log2).M.cost ≤ CurveScalar.bound P.val.curve P.val.q.log2 ∧
    (CurveScalar.machine P.val.curve P.val.q.log2).M.run (input P r (P.val.g1 a.val)) =
      PMF.pure (P.val.curve.encPoint (P.val.curve.smul a.val
        (readPoint P.val (BLSGroupROM.reveal P β (false,r))))) := by
  have hw : readPoint P.val (BLSGroupROM.reveal P β (false,r)) = BLSArithmetic.point P r.val := by
    rw [read_eq]
    exact BLSExtraction.read_encoded P _ (BLSArithmetic.point_reduced P _)
  obtain ⟨cost,law⟩ := BLSArithmetic.sign_core P r a.val
  refine ⟨cost,law.trans (congrArg PMF.pure ?_)⟩
  rw [hw,BLSArithmetic.scalar_point]
  apply (CurveOrder.encoded_eq P.val.curve (BLSArithmetic.valid P) _ _).mpr
  simp [Nat.mul_comm,Params.q]

end Foundations.BonehFranklin.Extraction
