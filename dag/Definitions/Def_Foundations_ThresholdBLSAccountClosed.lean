import Definitions.Def_Foundations_ThresholdBLSRosterBudget
import Definitions.Def_Foundations_ThresholdBLSExtractBudget
import Definitions.Def_Foundations_ThresholdBLSAccountRelayBudget
import Definitions.Def_Foundations_ThresholdBLSAccountEndpoint

/-! The accountable two-stage reduction has a single polynomial in the public
field widths, roster capacity, rejection rounds, input length and source cost. -/
namespace Foundations.ThresholdBLSAccountClosed
open SigabaNeo Cslib Pairing MerkleBounds ThresholdBLSLinear ThresholdBLSSource ThresholdBLSBudgetRules
open ThresholdBLSRowTape ThresholdBLSAccountChoices Probability.PMF

structure Inputs where
  p : Certified.Params
  adv : Adversary
  cap : Limits
  input : W
  rounds : ℕ

def size (i : Inputs) := ThresholdBLSScalarBudget.size i.p+i.cap.roster+i.rounds+i.input.length+
  i.adv.select.cost+i.adv.attack.cost

noncomputable def reduced (i : Inputs) := ThresholdBLSAccountEndpoint.reduction i.p i.adv i.cap i.input i.rounds

theorem budget : Poly size (fun i => (reduced i).cost) := by
  have hp : Poly size (fun i => ThresholdBLSScalarBudget.size i.p) := linear (by intro i;unfold size;omega)
  have hn : Poly size (fun i => i.cap.roster) := linear (by intro i;unfold size;omega)
  have ht : Poly size (fun i => i.rounds) := linear (by intro i;unfold size;omega)
  have hx : Poly size (fun i => i.input.length) := linear (by intro i;unfold size;omega)
  have hs : Poly size (fun i => i.adv.select.cost) := linear (by intro i;unfold size;omega)
  have ha : Poly size (fun i => i.adv.attack.cost) := linear (by intro i;unfold size;omega)
  let I := fun i : Inputs => ThresholdBLSRosterRuntime.machine i.p i.cap.roster i.rounds i.adv.select i.input
  have hi : Poly size (fun i => (I i).cost) := ThresholdBLSRosterBudget.runtime _ _ _ _ _ hp hn ht hs hx
  have hat : Poly size (fun i => i.adv.attack.time) := ha.of_le (by intro i;unfold Machine.cost;omega)
  have hg := g1WidthP _ hp
  have hb : Poly size (fun i => ThresholdBLSAccountGame.budget i.p (I i) i.adv.attack) :=
    (((((MerkleBounds.const 2).mul hg).add ((MerkleBounds.const 4).mul hat)).add
      ((MerkleBounds.const 4).mul (ThresholdBLSBudgetRules.time hi))).add (MerkleBounds.const 6))
  have he := actual (s:=fun i : Inputs => ThresholdBLSDynamicTail.tail i.p i.cap.roster
    (ThresholdBLSAccountGame.budget i.p (I i) i.adv.attack)) (ThresholdBLSExtractBudget.tail _ _ _ hp hn hb)
  exact ThresholdBLSAccountRelayBudget.uniform I _ _ _ _ hi he ha (g2WidthP _ hp) hg

theorem endpoint : ∃ c e : ℕ, ∀ (i : Inputs) {M : Type} [Fintype M] [DecidableEq M] [Inhabited M]
    (code : M ↪ W) (Q : ℕ), (reduced i).cost ≤ c*(size i+1)^e ∧
    ThresholdBLSCoins.survival i.rounds ^ i.cap.roster *
      prob (ThresholdBLSAccountSource.experiment i.p code i.adv i.cap i.input Q) (·=true) ≤
      prob (BLSForgery.experiment i.p code Q (reduced i)) (BLSMarking.eligible Q) := by
  obtain ⟨c,e,h⟩ := budget
  exact ⟨c,e,fun i _ _ _ _ code Q => ⟨h i,ThresholdBLSAccountEndpoint.bound i.p code i.adv i.cap i.input i.rounds Q⟩⟩
end Foundations.ThresholdBLSAccountClosed
