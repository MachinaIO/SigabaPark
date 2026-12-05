import Definitions.Def_Foundations_GuardedFallbackMachine

/-! The two guarded experiments get explicit one-oracle distinguishers with the caller's original input. -/
namespace Foundations.GuardedFallbackReduction
open SigabaNeo Cslib
open GuardedStateRelay (W)
open GuardedFallbackMachine (serve finish joint)
noncomputable def driver (A : Machine 1) (pw : W) := ThresholdOracleDriver.driver A pw 0 1
noncomputable def reduction (E : Machine) (H : ℕ) (b : Bool) (A : Machine 1) (pw : W) :=
  GuardedFallbackMachine.machine E H b (driver A pw)
theorem game {σ : Type} (E : Machine) (H : ℕ) (b : Bool) (A : Machine 1) (pw : W) (e : W → W)
    (eval : ∀ q : W,q.length≤(driver A pw).time → E.run q=PMF.pure (e q))
    (O : Fin 1 × W → StateT σ PMF W) (out : ∀ q s,∀ z∈(O (0,q) s).support,z.1.length≤H) (u : σ) :
    (reduction E H b A pw).runWith O [] u =
      (A.runWith (serve O e) pw (some [],u)).map (fun z =>
        ([if z.2.1.isNone then b else MAC.Accepts z.1],z.2.2)) := by
  rw [reduction,GuardedFallbackMachine.run E H b _ e eval O out]
  unfold driver joint
  rw [ThresholdOracleDriver.law _ _ _ _ _ _ _ (by
    intro q s z hz;rw [finish,PMF.mem_support_pure_iff] at hz;subst z
    simp only [GuardedExitPort.value,ite_true];split <;> simp) _ (by simp),PMF.pure_bind,PMF.map_bind,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext z
  simp only [finish,PMF.pure_map,Function.comp_apply,GuardedExitPort.value,ite_true]
  cases z.2.1 <;> simp [GuardedPrefixHost.enc,GuardedPacketFrames.log]
theorem cost (E : Machine) (H : ℕ) (b : Bool) (A : Machine 1) (pw : W) :
    let T := (driver A pw).time
    (reduction E H b A pw).cost≤
      (InlineFwd.fwdFactor0 (GuardedFallbackMachine.family E T H b) (GuardedFallbackMachine.clock E T H b)
        (T+H+1) (GuardedPrefixHost.enc (some [])).length*InlineFwd.wsFactor (GuardedPrefixHost.enc (some [])).length)*
      (4*(1+pw.length+A.cost+39)^7) := by
  apply (InlineFwd.cost_fwdMachine_le _ ..).trans
  apply Nat.mul_le_mul_left
  simpa [driver] using ThresholdOracleDriver.cost_uniform A pw 0 1
end Foundations.GuardedFallbackReduction
