import Definitions.Def_Foundations_ThresholdGapRawBound

/-! A numerical bound with a common ordinary-PKE distinguishing bound on
the actual residual programs reachable before setup. Roster enumeration has
exponential worst-case loss when the threshold varies. -/
namespace Foundations.ThresholdGapRawSecurity
open SigabaNeo Cslib ThresholdGapRawPause ThresholdGapRawPolicy ThresholdGapRawCold ThresholdGapRawBound ThresholdGapRawGame
open ThresholdGapGames GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)

def bounded (D : DefaultPair p) (l : ℕ) (ε : ℝ) : Run Bool → ℕ → Prop
  | .pure _,_ => True
  | .liftBind (.inl _) f,j => ∀ r,bounded D l ε (f r) j
  | .liftBind (.inr _) _,0 => True
  | .liftBind (.inr z) f,j+1 =>
    match detect p z with
    | none => bounded D l ε (f []) j
    | some L => ∀ J : Finset (Fin p.n),L.val⊆J → J.card<p.t → ∀ i∉J,∀ side : Bool,
        let A := adapter p b S E D L.val f j
        |(ThresholdGapChosen.ordinary p b S E l i J L.val side A false true).toReal-
         (ThresholdGapChosen.ordinary p b S E l i J L.val side A true true).toReal|≤ε

theorem cap (D : DefaultPair p) (l : ℕ) (ε : ℝ) (hε : 0≤ε) (A : Run Bool) (j : ℕ)
    (bound : bounded p b S E D l ε A j) :
    envelope p b S E D l A j≤(2:ℝ)^p.n*(2*p.n*ε) := by
  induction A generalizing j with
  | pure v => change 0≤_;positivity
  | liftBind z f ih =>
    cases z with
    | inl n => exact Finset.sup'_le _ _ (fun i _ => ih i j (bound i))
    | inr z =>
      cases j with
      | zero => change 0≤_;positivity
      | succ j =>
        cases eq : detect p z with
        | none =>
          simp only [envelope,bounded,eq] at bound ⊢
          exact ih [] j bound
        | some L =>
          simp only [envelope,bounded,eq] at bound ⊢
          unfold ThresholdGapRawGame.loss
          let T := ThresholdGapRosterSum.sets p.n p.t
          have one (J : Finset (Fin p.n)) (hj : J∈T) (h : L.val⊆J) (side : Bool) :
              ThresholdGapChosenBound.charge p b S E l J L.val side (adapter p b S E D L.val f j)≤p.n*ε := by
            unfold ThresholdGapChosenBound.charge
            convert Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin p.n => ε) (fun i _ => ?_) using 1
            · simp
            · split <;> rename_i hi
              · exact hε
              · exact bound J h (Finset.mem_filter.mp hj).2 i hi side
          calc _ ≤ ∑ J∈T,(2*p.n*ε : ℝ) := by
                    apply Finset.sum_le_sum;intro J hj;split <;> rename_i sub
                    · linarith [one J hj sub false,one J hj sub true]
                    · positivity
               _ = T.card*(2*p.n*ε) := by simp
               _ ≤ _ := by
                    gcongr
                    exact_mod_cast (show T.card≤2^p.n by simpa using Finset.card_le_univ T)

theorem security (D : DefaultPair p) (l : ℕ) (hc : PKE.Correct b E) (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) l)
    (leg : Domain p b S) (priv : SecretSharing.Secure (Z:=words) (sp p) S) (A : Machine 3)
    (ε : ℝ) (hε : 0≤ε) (ordinary : ∀ j<A.time,bounded p b S E D l ε (bitProgram p A) j) :
    |outputsOne (A.runWith (decOracle p (implementation p b S E) false) (ThresholdDec.paramsWord p) {})-
      outputsOne (A.runWith (decOracle p (implementation p b S E) true) (ThresholdDec.paramsWord p) {})|≤
      A.time*((2:ℝ)^p.n*(2*p.n*ε)) := by
  apply (full p b S E D l hc width leg priv A).trans
  simpa using Finset.sum_le_sum (s:=Finset.range A.time) (fun j hj => cap p b S E D l ε hε _ j (ordinary j (Finset.mem_range.mp hj)))

theorem empty (I : Impl ThresholdDec.sig) (noPair : ¬Nonempty (DefaultPair p)) :
    decOracle p I false=decOracle p I true := by
  classical
  funext z s
  unfold decOracle
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  rename_i h
  exact (noPair ⟨⟨_,_,h.1,h.2.2.2⟩⟩).elim

end Foundations.ThresholdGapRawSecurity
