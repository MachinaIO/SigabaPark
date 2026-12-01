import Definitions.Def_Foundations_OneAssociatedPrivacyTrial
import Definitions.Def_Foundations_OneAssociatedPrivacyBudget
import Definitions.Def_Foundations_OneAssociatedSigningBudget

/-! The complete two-port one-time authenticated-encryption reduction of
Theorem 9.5, with a concrete one-channel cipher observer and a concrete
one-channel MAC adversary for each selected trial. -/
namespace Foundations.OneAssociatedFinalReduction
open SigabaNeo Cslib OneAssociatedGame
open OneAssociatedPrivacyTrial (observer)
noncomputable def upper (p : Params) (E : Impl Cipher.sig) (I : Impl MAC.sig) (A : Machine 2) :=
  let R := (E.machine Cipher.Alg.enc).time
  let N := OneAssociatedPrivacyExchange.scale p A.time R I (List.replicate p.mac.keyLen false)
  fixFactor (publicWord p).length*(CSM.RedJointCost.factorFor 2 1*(OneAssociatedPrivacyBudget.work p A.time R N I)^20*A.cost)
theorem cost (p : Params) (E : Impl Cipher.sig) (I : Impl MAC.sig) (A : Machine 2) (k : W) (hk : k.length=p.mac.keyLen) :
    (observer p E I k A).cost≤upper p E I A := by
  apply (Machine.cost_fixInput_le ..).trans
  apply Nat.mul_le_mul_left
  simpa only [upper,OneAssociatedPrivacyExchange.scale,hk,List.length_replicate] using
    OneAssociatedPrivacyBudget.cost p I k A (E.machine Cipher.Alg.enc).time
private theorem mixture {σ : Type} (p : Cipher.Params) (E : Impl Cipher.sig) (n U : ℕ) (f : W → Machine 1) (v : Bool → PMF (W × σ))
    (law : ∀ b,(v b).map Prod.fst=((uniformWord n).bind fun k => Cipher.ssExp p E b (f k)).map Prod.fst)
    (costed : ∀ k,k.length=n → (f k).cost≤U) (secure : Cipher.SemanticallySecure p E) :
    |outputsOne (v true)-outputsOne (v false)|≤Real.sqrt ((U:ℝ)/2^p.secBits) := by
  have mix (b : Bool) : outputsOne (v b)=outputsOne ((uniformWord n).bind fun k => Cipher.ssExp p E b (f k)) := by rw [GGM.outputsOne_eq,law,GGM.outputsOne_eq]
  rw [mix,mix]
  apply CSKit.abs_outer_bind_sub_le
  intro k hk
  change |outputsOne (Cipher.ssExp p E true (f k))-outputsOne (Cipher.ssExp p E false (f k))|≤_
  rw [abs_sub_comm,←Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^p.secBits)).mpr
  rw [mul_comm]
  exact (secure (f k)).trans (by exact_mod_cast costed k (BitString.length_of_mem_support_uniformList hk))
theorem privacy (p : Params) (E : Impl Cipher.sig) (I : Impl MAC.sig) (A : Machine 2) (secure : Cipher.SemanticallySecure p.cipher E) :
    |outputsOne (OneAssociatedCCA.privacy p E I true A)-outputsOne (OneAssociatedCCA.privacy p E I false A)|≤
      Real.sqrt ((upper p E I A:ℝ)/2^p.cipher.secBits) :=
  mixture p.cipher E p.mac.keyLen (upper p E I A) (fun k => observer p E I k A) (fun b => OneAssociatedCCA.privacy p E I b A)
    (OneAssociatedPrivacyTrial.law p E I A) (cost p E I A) secure
theorem advantage (p : Params) (E : Impl Cipher.sig) (I : Impl MAC.sig) (A : Machine 2) (admit : OneAssociatedCCA.Admitted p E I)
    (secure : Cipher.SemanticallySecure p.cipher E)
    (quota : ∀ V : Machine 1,WinBits p.mac.secBits V.cost (prob (EtM.OneTime.forge p.mac I V) (·=true))) :
    |outputsOne (real p E I true A)-outputsOne (real p E I false A)|≤
      Real.sqrt ((upper p E I A:ℝ)/2^p.cipher.secBits)+
        2*(∑ j ∈ Finset.range A.time,(OneAssociatedSigningBudget.upper p E A (I.machine MAC.Alg.sign).time j:ℝ)/2^p.mac.secBits) := by
  exact (OneAssociatedSigningBudget.advantage p E I A admit quota).trans (add_le_add (privacy p E I A secure) le_rfl)
end Foundations.OneAssociatedFinalReduction
