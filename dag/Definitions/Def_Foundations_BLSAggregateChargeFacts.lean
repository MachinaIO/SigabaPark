import Definitions.Def_Foundations_BLSAggregateCharges
namespace Foundations.BLSAggregateTotal
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSRecognition BLSAggregateHost MerkleBounds
variable {I : Type} [Fintype I] [DecidableEq I] (P : Certified.Params) (code : I ↪ Word)
variable (K : Subgroup P) (R : Message code) (T : Transfer P)
variable (pop : Bool) (Q t L M : ℕ) (A : Machine (ops pop))
local notation "j" => arg P code K R T pop Q t L M A
local notation "X" => resources P code K R T pop Q t L M A
theorem sizes :
    A.cost+(j).B+(j).read+(j).cap≤X ∧ BLSAggregateSetupCost.size (init P Q t L)≤X ∧
    BLSAggregateReplyCost.size (publicArgs P code K R Q t L A.time)≤X ∧
    BLSAggregateFoldCostBase.size (terminalArgs P code K R T Q t L A.time M)≤X := by
  have Z (a b c d e f g : ℕ) : let x := a+b+c+d+e+f+g; a+b+c+d≤x ∧ e≤x ∧ f≤x ∧ g≤x := by dsimp;omega
  exact Z A.cost (packet P Q L A.time) (read P) (cap P Q L A.time) (BLSAggregateSetupCost.size (init P Q t L))
    (BLSAggregateReplyCost.size (publicArgs P code K R Q t L A.time))
    (BLSAggregateFoldCostBase.size (terminalArgs P code K R T Q t L A.time M))
theorem installEq : (j).install = BLSAggregateSetup.machine P pop Q t L := rfl
theorem finishEq : (j).finish = (BLSAggregatePost.machine P code K R T pop Q t L (dict A.time M) (A.time+1) M (packet P Q L A.time)).M := rfl
theorem portEq (o : Fin (ops pop)) : (j).port o =
    BLSAggregatePublic.port P code K R pop Q t L (count A.time+1) (packet P Q L A.time) o := rfl
end Foundations.BLSAggregateTotal
