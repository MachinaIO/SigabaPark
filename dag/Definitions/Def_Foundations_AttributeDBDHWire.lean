import Definitions.Def_Foundations_BLSReferenceBound
import Definitions.Def_Foundations_AttributeDBDHGame
import Definitions.Def_Foundations_ThresholdBLSTwistWire
/-! # Reading the certified asymmetric DBDH challenge
The source and target decoders use the fixed group-encoding widths. The
zero-a branch translates the challenge by e(B,C), preserving a uniform
ideal target and ensuring the programming coefficient is invertible. -/
namespace Foundations.AttributeDBDHWire
open Cslib Pairing PairingFunctionalEvaluation BLSArithmetic AttributeDBDHKeys AttributeDBDHView AttributeDBDHGame
variable (P : Certified.Params) {I : Type}
abbrev W := List Bool
def take2 (l : ℕ) (w : W) := (w.take l,w.drop l)
theorem take2_append (l : ℕ) (w v : W) (len : w.length=l) : take2 l (w++v)=(w,v) := by
  subst l; simp [take2]
def fields : ℕ → W → Ext
  | 0,_ => []
  | n+1,w =>
    let uv := take2 (2*P.val.curve.width) w
    ThresholdBLSTwistWire.read2 P uv.1 :: fields n uv.2
theorem decodedGT (z : Ext) (h : Target.Reduced P.val z) : fields P P.val.n (P.val.encGT z)=z := by
  obtain ⟨len,h⟩ := h
  rw [←len] at h ⊢
  clear len
  induction z with
  | nil => rfl
  | cons x xs ih =>
    have hx := h 0 (by simp)
    have good : BLSKeyEncoding.good P x := by simpa [Params.coeff,BLSKeyEncoding.good] using hx
    have tail (j) (hj : j<xs.length) := h (j+1) (by simpa using hj)
    have wlen : (P.val.enc2 x).length=2*P.val.curve.width := by simp [Params.enc2,DLog.bitsLE];omega
    change ThresholdBLSTwistWire.read2 P (take2 _ (P.val.enc2 x++P.val.encGT xs)).1 ::
      fields P xs.length (take2 _ (P.val.enc2 x++P.val.encGT xs)).2 = x::xs
    rw [take2_append _ _ _ wlen,ThresholdBLSTwistWire.element P x good,ih]
    simpa [Params.coeff] using tail
structure Input where
  a : BasePoint
  a₂ : TwistPoint
  b : BasePoint
  c : TwistPoint
  z : Ext
def unpack (w : W) : Input :=
  let x := take2 (2*P.val.curve.width+1) w
  let y := take2 (4*P.val.curve.width+1) x.2
  let u := take2 (2*P.val.curve.width+1) y.2
  let v := take2 (4*P.val.curve.width+1) u.2
  ⟨BLSExtraction.readPoint P x.1,ThresholdBLSTwistWire.read P y.1,BLSExtraction.readPoint P u.1,
    ThresholdBLSTwistWire.read P v.1,fields P P.val.n v.2⟩
theorem unpack_law (a b c z : F P) :
    unpack P (bdhInput P.val a.val b.val c.val++P.val.gt z.val) =
    ⟨source P a,twist P a,source P b,twist P c,target P z⟩ := by
  have g1 (x : F P) : (P.val.g1 x.val).length=2*P.val.curve.width+1 := CurvePoint.point_len ..
  have g2 (x : F P) : (P.val.g2 x.val).length=4*P.val.curve.width+1 := BLSReference.g2_len ..
  have read₁ (x : F P) : BLSExtraction.readPoint P (P.val.g1 x.val)=source P x :=
    BLSExtraction.read_encoded P _ (point_reduced P _)
  have read₂ (x : F P) : ThresholdBLSTwistWire.read P (P.val.g2 x.val)=twist P x :=
    ThresholdBLSTwistWire.decode P _ (BLSKeyEncoding.scalar P _)
  unfold unpack bdhInput
  simp only [List.append_assoc,take2_append _ _ _ (g1 _),take2_append _ _ _ (g2 _),read₁,read₂]
  exact congrArg (Input.mk _ _ _ _) (decodedGT P (target P z) (Target.reduced_pow _ (Params.primes_of_check P.property.1).1.pos ..))
def repaired (input : Input) :=
  if input.a=source P 0 then
    {input with a := source P 1,a₂ := twist P 1,z := P.val.mul input.z (P.val.pair input.b input.c)}
  else input
def nonzero (a : F P) := if a=0 then 1 else a
theorem pos (a : F P) : nonzero P a ≠ 0 := by by_cases h : a=0 <;> simp [nonzero,h]
theorem src_zero (a : F P) : source P a=source P 0 ↔ a=0 := by
  constructor
  · intro h
    have en := congrArg P.val.curve.encPoint h
    have z := (CurveOrder.encoded_eq P.val.curve (valid P) _ _).mp en
    change a.val % P.val.q=(0 : F P).val % P.val.q at z
    apply ZMod.val_injective P.val.q
    simpa [Nat.mod_eq_of_lt (ZMod.val_lt _)] using z
  · rintro rfl; rfl
theorem repaired_real (a b c : F P) :
    repaired P ⟨source P a,twist P a,source P b,twist P c,target P (a*b*c)⟩ =
      ⟨source P (nonzero P a),twist P (nonzero P a),source P b,twist P c,target P (nonzero P a*b*c)⟩ := by
  by_cases h : a=0 <;> simp [repaired,src_zero,nonzero,h,pair,plus]
end Foundations.AttributeDBDHWire
