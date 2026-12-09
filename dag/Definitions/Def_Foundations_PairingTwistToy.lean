import Definitions.Def_Foundations_QuadraticPairingCipher
/-! # Three-element twist arithmetic certificate
For the order-three fixture, the generator and its negative are (5,3)
and (5,8) on the twist over the eleven-element base field. -/
namespace Foundations.PairingTwistToy
open Pairing QuadraticPairingCipher
def fixture (a : Fin 3) : TwistPoint :=
  if a=0 then none else if a=1 then some ((5,0),(3,0)) else some ((5,0),(8,0))
theorem generator (a : Fin 3) : toy.smul2 a.val toy.gen2 = fixture a := by
  fin_cases a <;> rfl
theorem multiply (a t : Fin 3) : toy.smul2 a.val (fixture t)=fixture (a*t) := by
  fin_cases a <;> fin_cases t <;> rfl
theorem add (a b : Fin 3) : toy.add2 (fixture a) (fixture b)=fixture (a+b) := by
  fin_cases a <;> fin_cases b <;> rfl
private theorem table (a b t : Fin 3) :
    toy.add2 (toy.smul2 a.val toy.gen2) (toy.smul2 b.val (toy.smul2 t.val toy.gen2)) =
      toy.smul2 (a+b*t).val toy.gen2 := by
  rw [generator a,generator t,multiply,add,generator]
theorem law : TwistLaw Certified.toy := by
  intro a b t
  exact table a b t
end Foundations.PairingTwistToy
