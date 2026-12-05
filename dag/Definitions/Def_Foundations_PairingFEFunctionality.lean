import Definitions.Def_Foundations_FE
import Definitions.Def_Foundations_PairingPolynomialFE
/-! # Book FE functionalities and their challenge restrictions
For public-index ABE the null key reveals the complete public attribute
vector. For fixed-dimension polynomial FE the null key leaks no coordinates.
Word encodings are explicit parameters of each functionality. -/
namespace Foundations.PairingFEFunctionality
open Pairing PairingFunctionalEvaluation AttributePairingFE PairingPolynomialFE
abbrev W := List Bool
variable {I : Type}
structure Codec (Fn Msg Val : Type) where
  fn : Fn ↪ W
  msg : Msg ↪ W
  val : Val ↪ W
  desc : W
abbrev AttributeInput (I : Type) := (I → Bool) × Ext
abbrev AttributeValue (I : Type) := Sum (I → Bool) Ext
def attributeFunction (code : Codec (Option (Policy I)) (AttributeInput I) (AttributeValue I)) : FE.Functionality where
  Fn := Option (Policy I)
  Msg := AttributeInput I
  Val := AttributeValue I
  encFn := code.fn
  encMsg := code.msg
  encVal := code.val
  desc := code.desc
  null := none
  F k m := match k with
    | none => some (.inl m.1)
    | some p => if allows m.1 p then some (.inr m.2) else none
theorem public_attributes (code : Codec (Option (Policy I)) (AttributeInput I) (AttributeValue I))
    (m₀ m₁ : AttributeInput I) :
    FE.Agrees (attributeFunction code) (attributeFunction code).null m₀ m₁ ↔ m₀.1=m₁.1 := by
  simp [FE.Agrees,attributeFunction]
variable (P : Certified.Params)
abbrev PolyKey := Option (PairingPolynomialFE.Polynomial I (F P))
def polynomial (code : Codec (PolyKey (I:=I) P) (I → F P) (F P)) : FE.Functionality where
  Fn := PolyKey (I:=I) P
  Msg := I → F P
  Val := F P
  encFn := code.fn
  encMsg := code.msg
  encVal := code.val
  desc := code.desc
  null := none
  F k m := k.map (fun f => evaluate P f m)
theorem polynomial_queries (code : Codec (PolyKey (I:=I) P) (I → F P) (F P))
    (f : PairingPolynomialFE.Polynomial I (F P)) (x y : I → F P) :
    FE.Agrees (polynomial P code) (some f) x y ↔ evaluate P f x=evaluate P f y := by
  simp [FE.Agrees,polynomial]
end Foundations.PairingFEFunctionality
