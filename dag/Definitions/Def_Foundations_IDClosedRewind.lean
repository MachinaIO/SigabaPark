import Definitions.Def_Foundations_SchnorrID_SimNExists
import Definitions.Def_Foundations_SigmaMachineRewind

/-! # Closing the three-channel impersonator on arbitrary public keys
Boneh–Shoup, Lemma 19.2 and Theorems 19.1/19.14. The oracle-free simulator
runs the actual impersonator on the direct game's parameter and key encoding,
stops before drawing the first verifier challenge, and emits challenge and
response at a well-formed finish. Its clock is specialized to public key width. -/
namespace Foundations.IDClosedRewind
open SigabaNeo Cslib Turing MultiTapeMachine SchnorrID SchnorrID.SimN
def digits (p : ID.Params) (A : Machine 3) := min (4*p.secBits+1) (A.time+1)-1
def full (p : ID.Params) (A : Machine 3) := decide (4*p.secBits+1 ≤ A.time+1)
def input (p : ID.Params) (y : List Bool) := encodeTuple [ID.paramsWord p,y]

theorem mirror (p : ID.Params) (A : Machine 3) (y : List Bool) :
    mirL y (digits p A) (full p A)=input p y ∨
    (mirL y (digits p A) (full p A)=(input p y).take (A.time+1) ∧ A.time+1<(input p y).length) := by
  rw [show input p y=mirL y (4*p.secBits) true from (mirL_full p y (4*p.secBits) rfl).symm]
  by_cases hf : 4*p.secBits+1 ≤ A.time+1
  · left;rw [show full p A=true by simp [full,hf],show digits p A=4*p.secBits by unfold digits;omega]
  · right;rw [show full p A=false by simp [full,hf],show digits p A=A.time by unfold digits;omega]
    simp only [mirL,ite_true,Bool.false_eq_true,ite_false]
    constructor
    · rw [List.take_append_of_le_length (by simp;omega),List.take_append_of_le_length (by simp;omega),List.take_replicate]
      congr 1;omega
    · simp;omega

noncomputable def numbering (p : ID.Params) (ℓ : ℕ) (A : Machine 3) := Fintype.equivFin (NS A ℓ (digits p A))
noncomputable def source (p : ID.Params) (ℓ : ℕ) (A : Machine 3) :=
  renPTM (simN A ℓ (digits p A) (full p A)) (numbering p ℓ A)
noncomputable def mark (p : ID.Params) (ℓ : ℕ) (A : Machine 3) := fun q => stopN ((numbering p ℓ A).symm q)
noncomputable def clock (p : ID.Params) (ℓ w : ℕ) (A : Machine 3) := Tsim A ℓ (digits p A) w
noncomputable def inverter (p : ID.Params) (ℓ w : ℕ) (A : Machine 3) (F : Machine) :=
  SigmaMachineRewind.attack (source p ℓ A) (mark p ℓ A) (clock p ℓ w A) F

theorem simulation (p : ID.Params) (ℓ w : ℕ) (A : Machine 3) (y : List Bool) (hy : y.length=w) :
    Nonempty (MachSim A (input p y) y ℓ (source p ℓ A) (mark p ℓ A) (clock p ℓ w A)) := by
  subst w
  exact ⟨(machSimN A ℓ (digits p A) (full p A) _ y (mirror p A y)).ren (numbering p ℓ A)⟩

theorem cost (p : ID.Params) (ℓ w : ℕ) (A : Machine 3) (F : Machine) :
    (inverter p ℓ w A F).cost ≤ 500000*101000000*(costK*A.cost*(w+ℓ+1)^costE)*F.cost := by
  apply (SigmaMachineRewind.cost ..).trans
  apply Nat.mul_le_mul_right;apply Nat.mul_le_mul_left
  rw [source,cost_ofPTM_ren]
  exact cost_simN_le A ℓ _ w _ (by unfold digits;omega)
end Foundations.IDClosedRewind
