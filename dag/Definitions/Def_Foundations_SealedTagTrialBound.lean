import Definitions.Def_Foundations_SealedTagTrialSemantic
import Definitions.Def_Foundations_SealedTagBlockReduction
import Definitions.Def_Foundations_OneAssociatedSigningTrial

/-! Replace every selected-signature trial in the MAC-then-encrypt reduction by its bit cost. -/
namespace Foundations.SealedTagTrialBound
open SigabaNeo Cslib Probability.PMF SealedTagOneSignature
open SealedTagTableSecurity (risk average)
noncomputable def machine (p : MAC.Params) (I : Impl MAC.sig) (v n t j : ℕ) (A : Machine 1) (w : W) :=
  (SealedTagTrialDriver.machine p A (I.machine MAC.Alg.sign).time v n t j).fixInput w
theorem fixed (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t j : ℕ) (A : Machine 1) (w x : W) :
    (machine p I v n t j A w).runWith (MAC.signOracle p I k) x [] =
      ProbOracleComp.runWith (MAC.signOracle p I k) (forger p v n t j A w) [] := by
  rw [machine,Machine.runWith_fixInput,SealedTagTrialSemantic.faithful,forger,ProbOracleComp.runWith_bind,
    ←show signed []=[] from rfl,simulation,PMF.bind_map,←PMF.bind_pure_comp]
  apply bind_congr_on_support
  intro z _
  rfl
theorem probability (p : MAC.Params) (I : Impl MAC.sig) (v n t j : ℕ) (A : Machine 1) (w : W) :
    risk p I v n t j A w true=EtM.OneTime.forge p I (machine p I v n t j A w) true := by
  unfold risk EtM.OneTime.forge
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro k
  apply congrArg ((uniformWord p.keyLen k)* ·)
  rw [fixed]
  exact (OneAssociatedSigningTrial.uncap p I k (forger p v n t j A w) (experiment p I k v n t j A w).1).symm
noncomputable def budget (p : MAC.Params) (I : Impl MAC.sig) (v n t j : ℕ) (A : Machine 1) (w : W) :=
  fixFactor w.length*(SealedTagTrialDriver.charge (SealedTagTrialDriver.config p A (I.machine MAC.Alg.sign).time v n t j)*
    ((2*n+2+29)*(2*(A.time+2)^2*A.cost)))
theorem cost (p : MAC.Params) (I : Impl MAC.sig) (v n t j : ℕ) (A : Machine 1) (w : W) :
    (machine p I v n t j A w).cost≤budget p I v n t j A w :=
  (Machine.cost_fixInput_le ..).trans (Nat.mul_le_mul_left _ (SealedTagTrialDriver.cost ..))
theorem bound (p : MAC.Params) (I : Impl MAC.sig) (v n t j : ℕ) (A : Machine 1) (w : W)
    (quota : ∀ M : Machine 1, WinBits p.secBits M.cost (prob (EtM.OneTime.forge p I M) (·=true))) :
    (risk p I v n t j A w true).toReal≤(budget p I v n t j A w:ℝ)/2^p.secBits := by
  have h := quota (machine p I v n t j A w)
  unfold WinBits prob at h
  rw [show {b : Bool | b=true}={true} from rfl,PMF.toOuterMeasure_apply_singleton] at h
  rw [probability]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2^p.secBits)).mpr
  rw [mul_comm]
  exact h.trans (by exact_mod_cast cost p I v n t j A w)
theorem integrity (s k : ℕ) (J : Impl PRF.sig) (p : MAC.Params) (I : Impl MAC.sig) (v d L m t : ℕ) (hl : L≤2^d)
    (fits : ∀ msg,MAC.IsMsg p msg → msg.length+t≤L*m)
    (width : ∀ key∈(uniformWord p.keyLen).support,∀ msg, MAC.IsMsg p msg → ∀ tag∈(MAC.sign p I key msg).support,tag.length=t)
    (quota : ∀ M : Machine 1,WinBits p.secBits M.cost (prob (EtM.OneTime.forge p I M) (·=true))) (A : Machine 1) (w : W) :
    let D := SealedTagSwitch.keyed s k (v+d) m J
    let a := SealedTagBlockReduction.observer p I v d L m t hl A w
    (average p I v (L*m) t A w (D.map (SealedTagCounterRows.wide v d L m hl)) true).toReal≤
      |SealedTagSwitch.observes D a-SealedTagSwitch.observes (uniformOfFintype (PRF.Funs (v+d) m)) a|+
        (A.time.choose 2:ℝ)/2^v+(∑ j∈Finset.range A.time,(budget p I v (L*m) t j A w:ℝ)/2^p.secBits)+
        (SealedTagFreshMachine.budget p (L*m) t:ℝ)/2^p.secBits := by
  apply (SealedTagBlockReduction.block_bound s k J p I v d L m t hl fits width quota A w).2.trans
  exact add_le_add_left (add_le_add_right (Finset.sum_le_sum fun j _ => bound p I v (L*m) t j A w quota) _) _
end Foundations.SealedTagTrialBound
