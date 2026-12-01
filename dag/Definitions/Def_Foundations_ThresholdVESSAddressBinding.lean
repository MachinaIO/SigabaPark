import Definitions.Def_Foundations_ThresholdVESSPublicVerify
import Definitions.Def_Foundations_FiatShamirROMSound

/-! The salted commitment address binds the entire adaptively chosen dealer board. -/
namespace Foundations.ThresholdVESSAddressBinding
open SigabaNeo Cslib ThresholdVESSBoardTape ThresholdVESSBitPlan ThresholdVESSProgrammedProof
variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)
def elt (B : Board (Additive H) N k d) : Job k N d → Additive H
  | .inl a => B.commitment a
  | .inr (i,j,false) => (B.ciphertext i j).1
  | .inr (i,j,true) => (B.ciphertext i j).2

theorem encoded (w : ℕ) (hw : P≤2^w) : Function.Injective (ThresholdVESSBoardProof.encode (N:=N) (k:=k) H w d) := by
  intro B C eq
  have vals (j : Job k N d) : elt H B j=elt H C j := by
    have he := List.map_inj_left.mp (encodeTuple_injective eq) j (ThresholdVESSRawWires.all_jobs j)
    have codes : ThresholdRSAUnitTape.word w (elt H B j).toMul.val=ThresholdRSAUnitTape.word w (elt H C j).toMul.val := by
      rcases j with a|⟨i,t,z⟩;· exact he
      cases z <;> exact he
    have num := congrArg SigabaNeo.Lattices.Algo.val codes
    unfold ThresholdRSAUnitTape.word at num
    rw [ModArith.toBits_lt_val (((elt H B j).toMul.val : ZMod P).val_lt.trans_le hw),
      ModArith.toBits_lt_val (((elt H C j).toMul.val : ZMod P).val_lt.trans_le hw)] at num
    exact Subtype.ext (Units.ext (ZMod.val_injective P num))
  cases B with
  | mk fields coeff =>
    cases C with
    | mk fields' coeff' =>
      congr 1
      · funext i j;exact Prod.ext (vals (.inr (i,j,false))) (vals (.inr (i,j,true)))
      · funext a;exact vals (.inl a)

theorem board (w b : ℕ) (hw : P≤2^w) (B C : Board (Additive H) N k d) (a a' s s' : ROM.Word)
    (eq : addr (ThresholdVESSSaltedROM.statement H g pk x w b B) a s=addr (ThresholdVESSSaltedROM.statement H g pk x w b C) a' s') : B=C := by
  have one := (List.cons.inj (encodeTuple_injective eq)).1
  have two := (List.cons.inj (encodeTuple_injective one)).1
  have three := encodeTuple_injective two
  apply encoded H w hw
  exact (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj three).2).2).2).1
end Foundations.ThresholdVESSAddressBinding
