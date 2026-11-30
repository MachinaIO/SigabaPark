import Definitions.Def_Foundations_ThresholdDecCancellation

/-! # The key-averaged CCA advantage on honest-target sessions -/
namespace Foundations.GenericThresholdDecC.KeyAverage
open SigabaNeo Cslib Threshold
open GenericThresholdSig (iid Word)
open ThresholdOracleProjection (observe)

noncomputable def averagedSession (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k r : ℕ) (bit : Bool) (A : Machine 3) :=
  (iid (PKE.keyGen b E) p.n).bind (fun ks =>
    A.runWith (session p b S E k r bit (GenericThresholdDec.pack ks)) (ThresholdDec.paramsWord p) (none,[]))

theorem chance_session (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k r : ℕ) (bit : Bool) (A : Machine 3) :
    Hybrid.chance p b S E k A bit r = outputsOne (averagedSession p b S E k r bit A) := by
  unfold Hybrid.chance
  rw [run_sessions]
  have output : ∀ {σ : Type} (μ : PMF (Word × σ)), outputsOne μ=prob (μ.map Prod.fst) (·=[true]) := by
    intro σ μ;unfold outputsOne prob;rw [PMF.toOuterMeasure_map_apply];rfl
  rw [output,output]
  unfold averagedSession
  simp [PMF.map_bind,PMF.map_comp,Function.comp_def]

private theorem partition {α : Type} (μ : PMF α) (W G : α → Prop) :
    prob μ W = prob μ (fun x => W x ∧ G x) + prob μ (fun x => W x ∧ ¬ G x) := by
  classical
  unfold prob
  rw [← ENNReal.toReal_add (HashSign.outer_ne_top μ _) (HashSign.outer_ne_top μ _)]
  apply congrArg ENNReal.toReal
  rw [PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply,← ENNReal.tsum_add]
  apply tsum_congr
  intro x
  by_cases hw : W x <;> by_cases hg : G x <;> simp [Set.indicator,hw,hg]

theorem honest_gap (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (bit : Bool) (A : Machine 3) :
    let μ := fun r => averagedSession p b S E k r bit A
    let honestWin := fun y : Word × Session p => y.1=[true] ∧ retain j y.2=none
    Hybrid.chance p b S E k A bit j - Hybrid.chance p b S E k A bit (j.val+1) =
      prob (μ j.val) honestWin - prob (μ (j.val+1)) honestWin := by
  classical
  intro μ honestWin
  let corruptWin := fun y : Word × Session p => y.1=[true] ∧ retain j y.2≠none
  have transcript : ((μ j.val).map (observe (retain j)))=((μ (j.val+1)).map (observe (retain j))) := by
    simp only [μ,averagedSession,PMF.map_bind]
    exact congrArg _ (funext fun ks => corrupt_transcript p b S E k j bit (GenericThresholdDec.pack ks) A)
  let hit := fun z : Option (Word × Session p) => ∃ s,z=some ([true],s)
  have recover (ν : PMF (Word × Session p)) : prob ν corruptWin = prob (ν.map (observe (retain j))) hit := by
    unfold prob
    rw [PMF.toOuterMeasure_map_apply]
    congr 2
    ext y
    cases h : retain j y.2 <;> simp [corruptWin,hit,observe,h] <;> aesop
  have hc : prob (μ j.val) corruptWin=prob (μ (j.val+1)) corruptWin := by
    rw [recover,recover,transcript]
  have part (r : ℕ) : Hybrid.chance p b S E k A bit r = prob (μ r) honestWin + prob (μ r) corruptWin := by
    rw [chance_session]
    exact partition (μ r) (fun y => y.1=[true]) (fun y => retain j y.2=none)
  rw [part,part,hc]
  ring

end Foundations.GenericThresholdDecC.KeyAverage
