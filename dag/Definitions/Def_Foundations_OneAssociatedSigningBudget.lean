import Definitions.Def_Foundations_OneAssociatedSigningTrial
import Definitions.Def_Foundations_SealedTagFreshSecurity

/-! A public resource bound for every selected signing trial. The cap is
independent of the sampled encryption key and of the challenge bit. -/
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Foundations.OneAssociatedSigningBudget
open SigabaNeo Cslib OneAssociatedGame OneAssociatedSigningMachine
open OneAssociatedSigningInline (base span)
noncomputable def preBudget (p : Params) (E : Impl Cipher.sig) (A : Machine 2) (lim j : ℕ) :=
  let L := replyLimit E lim
  let V := OneAssociatedFrozenDriver.machine A L j
  let B := V.time+(Cipher.paramsWord p.cipher).length+p.cipher.keyLen+(E.machine Cipher.Alg.enc).time
  let m := OneAssociatedChoice.overhead B (E.machine Cipher.Alg.enc).cost
  let f := RejectionCIWrapper.factor (RejectionCIDriver.machine A L).time A.time L j * RejectionCIDriver.factor A.time L * A.cost
  fixFactor (publicWord p).length*(CSM.RedJointCost.factorFor 2 1*(OneAssociatedSigningCost.work p V.time m lim (span B lim))^20*f)
theorem pre (p : Params) (E : Impl Cipher.sig) (A : Machine 2) (lim j : ℕ) (ke : W) (hk : ke.length=p.cipher.keyLen) (b : Bool) :
    (inner p E ke b A lim j).cost≤preBudget p E A lim j := by
  let V := OneAssociatedFrozenDriver.machine A (replyLimit E lim) j
  have h := OneAssociatedSigningCost.inline p E ke b V lim _ le_rfl
  apply (Machine.cost_fixInput_le ..).trans
  apply Nat.mul_le_mul_left
  apply h.trans
  dsimp only [preBudget,base]
  rw [hk]
  exact Nat.mul_le_mul_left _ (OneAssociatedFrozenDriver.cost ..)
private theorem monotone {d e : ℕ} (h : d≤e) (R : ℕ) (F : Machine) :
    NonceTerminalCost.budget d R F ≤ NonceTerminalCost.budget e R F := by
  unfold NonceTerminalCost.budget NonceTerminalRoutines.span NonceTerminalLocal.localBudget NonceSealTape.glueBudget
    NonceTerminalLocal.rawCost NonceSealTape.width
  dsimp only
  gcongr
noncomputable def terminal (T : ℕ) := (GGMHM.KM+6*3^42*65*241)*1024^2*(T+1)^8
noncomputable def upper (p : Params) (E : Impl Cipher.sig) (A : Machine 2) (lim j : ℕ) :=
  let U := preBudget p E A lim j
  let F := OneAssociatedTotalCandidate.machine A.time
  CSM.RedJointCost.factorFor 2 1*(NonceTerminalCost.budget (U+terminal A.time+3) lim F)^20*
    ((terminal A.time+29)*(2*(U+2)^2)*U)
private theorem composed (V : Machine 1) (F : Machine) (lim U f : ℕ) (hv : V.cost≤U) (hf : F.cost≤f) :
    (NonceTerminalMachine.machine V (NonceTerminalRoutines.core V F).time lim F).cost≤
      CSM.RedJointCost.factorFor 2 1*(NonceTerminalCost.budget (U+f+3) lim F)^20*((f+29)*(2*(U+2)^2)*U) := by
  have tv : V.time≤U := (show V.time≤V.cost from Nat.le_add_right ..).trans hv
  have tf := F.time_le_cost.trans hf
  let D := (NonceTerminalRoutines.core V F).time
  have hc : D≤U+f+3 := by change V.time+1+(F.time+2)≤_;omega
  exact (NonceTerminalCost.cost V D lim F).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (monotone hc lim F) 20))
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right tf _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right tv _) 2))) hv))
theorem cost (p : Params) (E : Impl Cipher.sig) (A : Machine 2) (lim j : ℕ) (ke : W) (hk : ke.length=p.cipher.keyLen) (b : Bool) :
    (machine p E ke b A lim j).cost≤upper p E A lim j := by
  obtain ⟨K,rfl,bd⟩ := OneAssociatedTotalCandidate.polynomial
  exact composed (inner p E ke b A lim j) (OneAssociatedTotalCandidate.machine A.time) lim (preBudget p E A lim j)
    (terminal A.time) (pre p E A lim j ke hk b) (bd A.time)
private theorem mixture (p : MAC.Params) (I : Impl MAC.sig) (n U : ℕ) (f : W → Machine 1)
    (costed : ∀ k,k.length=n → (f k).cost≤U)
    (quota : ∀ V : Machine 1, WinBits p.secBits V.cost (prob (EtM.OneTime.forge p I V) (·=true))) :
    prob ((uniformWord n).bind fun k => EtM.OneTime.forge p I (f k)) (·=true)≤(U:ℝ)/2^p.secBits := by
  have hc : 0≤(U:ℝ)/2^p.secBits := by positivity
  unfold prob
  rw [← ENNReal.toReal_ofReal hc]
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  apply CramerShoup.outer_bind_le_const
  intro ke h
  apply (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) hc).mpr
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2^p.secBits)).mpr
  rw [mul_comm]
  apply (quota (f ke)).trans
  exact_mod_cast costed ke (BitString.length_of_mem_support_uniformList h)
theorem risk (p : Params) (E : Impl Cipher.sig) (I : Impl MAC.sig) (A : Machine 2) (j : ℕ) (b : Bool)
    (quota : ∀ V : Machine 1, WinBits p.mac.secBits V.cost (prob (EtM.OneTime.forge p.mac I V) (·=true))) :
    OneAssociatedCCA.risk p E I b A j ≤ (upper p E A (I.machine MAC.Alg.sign).time j : ℝ)/2^p.mac.secBits := by
  exact (OneAssociatedSigningTrial.probability p E I A j b).le.trans
    (mixture p.mac I p.cipher.keyLen _ (fun ke => machine p E ke b A (I.machine MAC.Alg.sign).time j)
      (fun ke hk => cost p E A _ j ke hk b) quota)
theorem advantage (p : Params) (E : Impl Cipher.sig) (I : Impl MAC.sig) (A : Machine 2) (admit : OneAssociatedCCA.Admitted p E I)
    (quota : ∀ V : Machine 1, WinBits p.mac.secBits V.cost (prob (EtM.OneTime.forge p.mac I V) (·=true))) :
    |outputsOne (real p E I true A)-outputsOne (real p E I false A)| ≤
    |outputsOne (OneAssociatedCCA.privacy p E I true A)-outputsOne (OneAssociatedCCA.privacy p E I false A)|+
      2*(∑ j ∈ Finset.range A.time,(upper p E A (I.machine MAC.Alg.sign).time j : ℝ)/2^p.mac.secBits) := by
  have h := (OneAssociatedCCA.advantage p E I admit A).2.2
  have hh (b : Bool) := Finset.sum_le_sum (s:=Finset.range A.time) (fun j _ => risk p E I A j b quota)
  linarith [hh true,hh false]
end Foundations.OneAssociatedSigningBudget
