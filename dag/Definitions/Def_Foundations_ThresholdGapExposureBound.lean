import Definitions.Def_Foundations_ThresholdGapRawSecurity
import Definitions.Def_Foundations_ThresholdGapRosterLoss
import Mathlib.Data.Nat.Choose.Bounds

/-! A roster estimate for the raw game which depends on additional possible
openings after corruption. When this number is fixed, the guessing loss is
polynomial even if the corruption threshold grows with the server population. -/
namespace Foundations.ThresholdGapExposureBound
open SigabaNeo Cslib ThresholdGapRawPause ThresholdGapRawPolicy ThresholdGapRawCold ThresholdGapRawBound ThresholdGapRawGame
open ThresholdGapGames GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
open ThresholdGapRawSecurity (bounded)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)

theorem roster (n t c u : ℕ) (ht : t≤c+u+1) :
    ThresholdGapRosterLoss.number n t c≤(u+1)*(n+1)^u := by
  unfold ThresholdGapRosterLoss.number
  calc
    _ ≤ ∑ _r∈Finset.Ico c t,(n+1)^u := by
      apply Finset.sum_le_sum
      intro r hr
      have h := Finset.mem_Ico.mp hr
      exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left (by omega : n-c≤n+1) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
    _ = (t-c)*(n+1)^u := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

def reachable (u : ℕ) : Run Bool → ℕ → Prop
  | .pure _,_ => True
  | .liftBind (.inl _) f,j => ∀ r,reachable u (f r) j
  | .liftBind (.inr _) _,0 => True
  | .liftBind (.inr z) f,j+1 =>
    match detect p z with
    | none => reachable u (f []) j
    | some L => p.t≤L.val.card+u+1

theorem all_reachable (u : ℕ) (ht : p.t≤u+1) (A : Run Bool) (j : ℕ) : reachable p u A j := by
  induction A generalizing j with
  | pure => trivial
  | liftBind z f ih =>
    cases z with
    | inl => exact fun r => ih r j
    | inr z =>
      cases j with
      | zero => trivial
      | succ j =>
        simp only [reachable];split
        · exact ih [] j
        · omega

theorem cap (D : DefaultPair p) (l u : ℕ) (ε : ℝ) (hε : 0≤ε) (A : Run Bool) (j : ℕ)
    (bound : bounded p b S E D l ε A j) (room : reachable p u A j) :
    envelope p b S E D l A j≤(((u+1)*(p.n+1)^u : ℕ):ℝ)*(2*p.n*ε) := by
  induction A generalizing j with
  | pure => change 0≤_;positivity
  | liftBind z f ih =>
    cases z with
    | inl n => exact Finset.sup'_le _ _ (fun i _ => ih i j (bound i) (room i))
    | inr z =>
      cases j with
      | zero => change 0≤_;positivity
      | succ j =>
        cases eq : detect p z with
        | none =>
          simp only [envelope,bounded,reachable,eq] at bound room ⊢
          exact ih [] j bound room
        | some L =>
          simp only [envelope,bounded,reachable,eq] at bound room ⊢
          unfold ThresholdGapRawGame.loss
          rw [←Finset.sum_filter]
          let T := (ThresholdGapRosterSum.sets p.n p.t).filter (L.val⊆·)
          have one (J : Finset (Fin p.n)) (hj : J∈T) (side : Bool) :
              ThresholdGapChosenBound.charge p b S E l J L.val side (adapter p b S E D L.val f j)≤p.n*ε := by
            obtain ⟨hJ,hL⟩ := Finset.mem_filter.mp hj
            unfold ThresholdGapChosenBound.charge
            convert Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin p.n => ε) (fun i _ => ?_) using 1
            · simp
            · split <;> rename_i hi
              · exact hε
              · exact bound J hL (Finset.mem_filter.mp hJ).2 i hi side
          calc _ ≤ ∑ _J∈T,(2*p.n*ε : ℝ) := by
                    apply Finset.sum_le_sum
                    intro J hj;linarith [one J hj false,one J hj true]
               _ = (T.card:ℝ)*(2*p.n*ε) := by simp
               _ ≤ _ := by
                    apply mul_le_mul_of_nonneg_right _ (by positivity)
                    exact_mod_cast ((ThresholdGapRosterLoss.count p.n p.t L.val).le.trans (roster _ _ _ _ room))

theorem raw (D : DefaultPair p) (l u : ℕ) (hc : PKE.Correct b E) (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) l)
    (leg : Domain p b S) (priv : SecretSharing.Secure (Z:=words) (sp p) S) (A : Machine 3)
    (ε : ℝ) (hε : 0≤ε) (tests : ∀ j<A.time,bounded p b S E D l ε (bitProgram p A) j)
    (opens : ∀ j<A.time,reachable p u (bitProgram p A) j) :
    |outputsOne (A.runWith (decOracle p (implementation p b S E) false) (ThresholdDec.paramsWord p) {})-
      outputsOne (A.runWith (decOracle p (implementation p b S E) true) (ThresholdDec.paramsWord p) {})|≤
      A.time*((((u+1)*(p.n+1)^u : ℕ):ℝ)*(2*p.n*ε)) := by
  apply (full p b S E D l hc width leg priv A).trans
  simpa using Finset.sum_le_sum (s:=Finset.range A.time)
    (fun j hj => cap p b S E D l u ε hε _ j (tests j (Finset.mem_range.mp hj)) (opens j (Finset.mem_range.mp hj)))

end Foundations.ThresholdGapExposureBound
