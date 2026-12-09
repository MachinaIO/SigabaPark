import Definitions.Def_Foundations_ThresholdVESSBoardTape
import Definitions.Def_Foundations_ThresholdVESSSigma
import Mathlib.Algebra.Module.ZMod

/-! The modular board tape and the common-challenge proof use the same
public statement. Coefficient commitments and the two coordinates of every
encrypted bit are serialized in the order in which the dealer emits them. -/
namespace Foundations.ThresholdVESSBoardProof
open SigabaNeo Cslib ThresholdElGamalFull ThresholdVESSBoardTape ThresholdVESSBitPlan PrimeShamirTapeSchemes
variable {q N k P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ)
def groupModule (order : ∀ v : H,v^q=1) : Module (ZMod q) (Additive H) :=
  AddCommGroup.zmodModule fun x => congrArg Additive.ofMul (order x.toMul)

variable [Module (ZMod q) (Additive H)]
def scalar (a : ZMod q) (v : H) : (a • Additive.ofMul v).toMul=power v a := by
  change a • Additive.ofMul v=Additive.ofMul (v^a.val)
  conv_lhs => rw [←ZMod.natCast_zmod_val a]
  rw [Nat.cast_smul_eq_nsmul];rfl

def encode (w b : ℕ) (B : Board (Additive H) N k b) :=
  encodeTuple ((roster k N b).map fun j => ThresholdRSAUnitTape.word w
    (match j with
    | .inl s => (B.commitment s).toMul.val
    | .inr (i,a,false) => (B.ciphertext i a).1.toMul.val
    | .inr (i,a,true) => (B.ciphertext i a).2.toMul.val))

theorem compiled (w b : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (g : H) (pk : Fin N → H)
    (x : Fin N → ZMod q) (a : Fin k → ZMod q) (r : Fin (N*b) → ZMod q) :
    (tape x k P w b).run (encodeTuple [ThresholdRSAUnitTape.word w g.val,pack b a,
      flat (fun i => ThresholdRSAUnitTape.word w (pk i).val),pack b r]) =
      PMF.pure (encode H w b (plan (Additive.ofMul g) (fun i => Additive.ofMul (pk i)) x a (coin r))) := by
  rw [ThresholdVESSBoardTape.run w b hw hn hb g.val (fun i => (pk i).val) x a r]
  apply congrArg PMF.pure
  apply congrArg encodeTuple
  apply List.map_congr_left
  intro j _
  cases j with
  | inl z => simp [plan,output,scalar,power]
  | inr z =>
    rcases z with ⟨i,j,z⟩
    cases z <;> simp [plan,output,scalar,toMul_add,power]

end Foundations.ThresholdVESSBoardProof
