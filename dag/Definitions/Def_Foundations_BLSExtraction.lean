import Definitions.Def_Foundations_BLSSimulation

/-!
# Recovering the co-CDH answer from the wire encoding of a marked forgery

The input to extraction is the public challenge point, the mask, and the
forged signature word. Coordinate decoding reads the fixed-width point
format. The scalar tape program computes the result on its native register
layout. Its run law covers every signature accepted for a marked hash
coordinate under the stated target-power comparison law.
-/
namespace Foundations.BLSExtraction
open SigabaNeo SigabaNeo.Lattices.Algo Pairing BLSGroupROM BLSArithmetic ROM

variable (P : Certified.Params)

def readPoint (w : Word) : BasePoint :=
  match w with
  | true :: rest => some (val (rest.take P.val.curve.width),val (rest.drop P.val.curve.width))
  | _ => none

theorem read_encoded (U : BasePoint) (h : CurvePoint.reduced P.val.curve U) :
    readPoint P (P.val.curve.encPoint U) = U := by
  cases U with
  | none => rfl
  | some xy =>
    rcases xy with ⟨x,y⟩
    obtain ⟨hx,hy⟩ := h
    have bound (v : ℕ) (hv : v < P.val.curve.p) : v < 2^P.val.curve.width :=
      hv.trans Nat.lt_log2_self
    simp only [DLog.ECParams.encPoint,readPoint,DHM.bitsLE_eq_toBits]
    have take := List.take_append_length (l₁ := toBits P.val.curve.width x) (l₂ := toBits P.val.curve.width y)
    have drop := List.drop_append_length (l₁ := toBits P.val.curve.width x) (l₂ := toBits P.val.curve.width y)
    rw [length_toBits] at take drop
    rw [take,drop,ModArith.toBits_lt_val (bound _ hx),ModArith.toBits_lt_val (bound _ hy)]


def extractInput (u : BasePoint) (r : Scalar P) (sig : Word) : Word :=
  encodeTuple (CurveRound.registers P.val.curve P.val.q.log2 (P.val.q-r.val) u (readPoint P sig))

theorem marked_extract (hf : TargetFaithful P) (a b r : Scalar P) (sig : Word)
    (hv : Accepts P a (r+b) sig) :
    (CurveScalar.machine P.val.curve P.val.q.log2).M.run (extractInput P (point P a.val) r sig) =
      PMF.pure (P.val.g1 (a.val*b.val%P.val.q)) := by
  have hs := (verification_iff P hf a (r+b) sig).mp hv
  have he : sig = P.val.g1 (a.val*(r.val+b.val)%P.val.q) := by
    rw [hs]
    apply (CurveOrder.encoded_eq P.val.curve (valid P) _ _).mpr
    change (((r.val+b.val)%P.val.q)*a.val%P.val.q)%P.val.q = _
    simp [Pairing.Params.q,Nat.mod_mul_mod,Nat.mul_comm]
  let n := a.val*(r.val+b.val)%P.val.q
  have raw : readPoint P sig = point P n := by
    rw [he]
    exact read_encoded P (point P n) (point_reduced P n)
  unfold extractInput
  rw [raw]
  exact (extract_core P a b r _ rfl).2

end Foundations.BLSExtraction
