import Definitions.Def_Foundations_ThresholdGapRawCold
import Definitions.Def_Foundations_Impl_PRPSwitch

/-! Full raw Game 22.11 for the guarded generic scheme. The bound sums over
clock pivots and, at each pivot, maximizes only over fair choices before
setup. A successful setup contributes the explicit sum of ordinary-PKE
advantages for its actual coalition and residual wire-level program. -/
namespace Foundations.ThresholdGapRawBound
open SigabaNeo Cslib ThresholdGapGames ThresholdGapPivot ThresholdGapRawPolicy ThresholdGapRawPause
open ThresholdGapRawCold ThresholdGapRawGame GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)

noncomputable def envelope (D : DefaultPair p) (l : ℕ) : Run Bool → ℕ → ℝ
  | .pure _,_ => 0
  | .liftBind (.inl n) f,j => Finset.univ.sup' Finset.univ_nonempty (fun r : Fin (n+1) => envelope D l (f r) j)
  | .liftBind (.inr _) _,0 => 0
  | .liftBind (.inr z) f,j+1 =>
    match detect p z with
    | none => envelope D l (f []) j
    | some L => ThresholdGapRawGame.loss p b S E D l L.val f j

theorem selected (D : DefaultPair p) (l : ℕ) (hc : PKE.Correct b E) (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) l)
    (leg : Domain p b S) (priv : SecretSharing.Secure (Z:=words) (sp p) S) (A : Run Bool) (j : ℕ) :
    let μ := coldPrefix p (implementation p b S E) A j
    let val := fun bit => (μ.bind (outcome p b S E bit) true).toReal
    |val false-val true|≤envelope p b S E D l A j := by
  induction A generalizing j with
  | pure v => simp [coldPrefix,envelope,outcome]
  | liftBind z f ih =>
    cases z with
    | inl n =>
      dsimp only
      rw [coldPrefix,envelope,PMF.bind_bind,PMF.bind_bind]
      let F := fun r : Fin (n+1) => envelope p b S E D l (f r) j
      have le (r : Fin (n+1)) : F r≤Finset.univ.sup' Finset.univ_nonempty F := Finset.le_sup' _ (Finset.mem_univ r)
      apply PRPSwitch.abs_bind_sub_le
      · exact (abs_nonneg _).trans ((ih 0 j).trans (le 0))
      · intro r;exact (ih r j).trans (le r)
    | inr z =>
      cases j with
      | zero => simp [coldPrefix,envelope,PMF.bind_map,Function.comp_def,outcome]
      | succ j =>
        cases h : detect p z with
        | none => simpa only [coldPrefix,envelope,h] using ih [] j
        | some L =>
          simpa only [coldPrefix,envelope,h,PMF.pure_bind,outcome] using registered_bound p b S E D l L.val L.property f j hc width leg priv

noncomputable def bitProgram (A : Machine 3) : Run Bool := (fun w : Word => decide (w=[true])) <$> A.machine.runOracle A.time (ThresholdDec.paramsWord p)

private theorem accept {σ : Type} (μ : PMF (Word × σ)) :
    outputsOne μ=((μ.map (fun w => decide (w.1=[true]))) true).toReal := by
  unfold outputsOne prob
  rw [←PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  congr 2
  ext w;simp

theorem full (D : DefaultPair p) (l : ℕ) (hc : PKE.Correct b E) (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) l)
    (leg : Domain p b S) (priv : SecretSharing.Secure (Z:=words) (sp p) S) (A : Machine 3) :
    |outputsOne (A.runWith (decOracle p (implementation p b S E) false) (ThresholdDec.paramsWord p) {})-
      outputsOne (A.runWith (decOracle p (implementation p b S E) true) (ThresholdDec.paramsWord p) {})|≤
      ∑ j∈Finset.range A.time,envelope p b S E D l (bitProgram p A) j := by
  let I := implementation p b S E
  apply (ThresholdGapRawPause.reduction p I A).trans
  apply Finset.sum_le_sum
  intro j _
  let program := A.machine.runOracle A.time (ThresholdDec.paramsWord p)
  have same (bit : Bool) : outputsOne (splitRun p I bit program j {})=
      ((coldPrefix p I (bitProgram p A) j).bind (outcome p b S E bit) true).toReal := by
    rw [←factor p b S E bit,accept,←splice p I program j 0 bit,←splice p I (bitProgram p A) j 0 bit]
    unfold bitProgram
    rw [ProbOracleComp.runWith_map]
    simp only [PMF.map_comp,Function.comp_def,Prod.map,id_eq,program]
  rw [same false,same true]
  exact selected p b S E D l hc width leg priv _ _

end Foundations.ThresholdGapRawBound
