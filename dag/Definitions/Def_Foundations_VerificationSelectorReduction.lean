import Definitions.Def_Foundations_VerificationSelectorJoint

/-! The signed-pair and verification interfaces are reduced to a single native signing channel. -/
namespace Foundations.VerificationSelectorReduction
open SigabaNeo Cslib
open VerificationReplay (W Signed)
open VerificationCapture (Cursor wire)
open VerificationSelectorState (State)
open VerificationSelectorJoint (pack view action)
open VerificationSelectorExit (value)
set_option maxHeartbeats 1000000
theorem length (p : MAC.Params) (I : Impl MAC.sig) (k q : W) (s : Signed) :
    ∀ z∈(MAC.signOracle p I k (0,q) s).support,z.1.length≤(I.machine MAC.Alg.sign).time := by
  unfold MAC.signOracle
  split
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    rw [MAC.sign,Glue.out1_eq_map I MAC.Alg.sign rfl,PMF.support_map] at ht
    obtain ⟨u,hu,rfl⟩ := ht
    exact (ElGamalM.length_dec1_le _).trans (ElGamalM.length_le_time_of_mem _ _ _ hu)
  · simp

noncomputable def reduction (p : MAC.Params) (L i : ℕ) (A : Machine 2) : Machine 1 :=
  (VerificationSelectorFamily.machine p L i A.time (VerificationSelectorDriver.machine p A)).fixInput []

theorem output (p : MAC.Params) (I : Impl MAC.sig) (k : W) (i : ℕ) (A : Machine 2) (x : W) :
    (reduction p (I.machine MAC.Alg.sign).time i A).runWith (MAC.signOracle p I k) x []=
      ProbOracleComp.runWith (MAC.signOracle p I k)
        (VerificationSelector.selectQuery p (A.machine.runOracle A.time (MAC.paramsWord p)) [] i) [] := by
  let drv := VerificationSelectorDriver.machine p A
  let init : State := (.live i,[])
  let O := MAC.signOracle p I k
  let P := VerificationSelectorJoint.ports p I k A.time
  let J := VerificationSelectorFamily.host O p A.time
  have native := VerificationSelectorFamily.realized O p (I.machine MAC.Alg.sign).time i A.time drv [] ([] : Signed)
    (length p I k)
  have coupling := Relay.runWith_stateMap P J pack (VerificationSelectorJoint.coupled p I k A.time)
    (drv.machine.runOracle drv.time []) init
  change drv.runWith J [] (pack init)=(drv.runWith P [] init).map (fun z => (z.1,pack z.2)) at coupling
  have driver := VerificationSelectorDriver.law p I k i A
  have rel := Relay.runWith_stateMap (action p I k) (VerificationCaptureGame.oracle p I k) view
    (VerificationSelectorJoint.action_view p I k) (A.machine.runOracle A.time (MAC.paramsWord p)) init
  change A.runWith _ _ (view init)=(A.runWith (action p I k) _ init).map (fun z => (z.1,view z.2)) at rel
  have core : drv.runWith P [] init=(A.runWith (action p I k) (MAC.paramsWord p) init).map
      (fun z => ((value z.2.1).take A.time,z.2)) := by
    dsimp only [drv,P,VerificationSelectorDriver.machine,VerificationSelectorJoint.ports]
    rw [ThresholdOracleDriver.law _ _ _ _ _ _ _
        (by intro w s z hz;rw [PMF.mem_support_pure_iff] at hz;subst z;exact List.length_take_le ..) _ (by simp)]
    rw [PMF.pure_bind];rfl
  rw [reduction,Machine.runWith_fixInput,native]
  change ((drv.runWith J [] (pack init)).map _)=_
  rw [coupling,core,PMF.map_comp,PMF.map_comp,←driver]
  rw [VerificationSelectorDriver.machine,VerificationSelectorDriver.ports,ThresholdOracleDriver.law _ _ _ _ _ _ _
    (by intro w s z hz;rw [VerificationSelectorDriver.finish,PMF.mem_support_pure_iff] at hz;subst z;exact List.length_take_le ..) _ (by simp),PMF.pure_bind]
  change _=((A.runWith (VerificationCaptureGame.oracle p I k) _ (view init)).bind _).map _
  rw [rel,PMF.bind_map,PMF.map_bind]
  simp only [VerificationSelectorDriver.finish,PMF.pure_map]
  rw [PMF.map]
  apply congrArg (PMF.bind _)
  funext z
  obtain ⟨w,v,s⟩ := z
  cases v <;> simp [Function.comp_def,pack,view,value,wire,VerificationCaptureGame.result,SigabaNeo.Tape.hd]

theorem bound (p : MAC.Params) (I : Impl MAC.sig) (A : Machine 2) :
    MAC.vqExp p I A true≤∑ i∈Finset.range A.time,
      MAC.forgeExp p I (reduction p (I.machine MAC.Alg.sign).time i A) true := by
  have h := (VerificationQueryBound.native_bound p I A).2
  simpa only [MAC.forgeExp,output,VerificationSelector.test] using h

theorem budget (p : MAC.Params) (L i : ℕ) (A : Machine 2) :
    let d := VerificationSelectorDriver.machine p A
    let s := (VerificationSelectorState.enc (.live i,[])).length
    (reduction p L i A).cost ≤ fixFactor 0*(InlineFwd.fwdFactor0 (VerificationSelectorFamily.family p d.time L i A.time)
      (VerificationSelectorFamily.clock p d.time L i A.time) (VerificationSelectorFamily.outLen L A.time) s*
        InlineFwd.wsFactor s*(4*(A.time+(MAC.paramsWord p).length+A.cost+39)^7)) := by
  dsimp only
  exact (Machine.cost_fixInput_le ..).trans (Nat.mul_le_mul_left _ ((VerificationSelectorFamily.cost ..).trans
    (Nat.mul_le_mul_left _ (VerificationSelectorDriver.cost p A))))
end Foundations.VerificationSelectorReduction
