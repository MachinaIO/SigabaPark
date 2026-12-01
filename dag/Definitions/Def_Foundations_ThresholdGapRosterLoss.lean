import Definitions.Def_Foundations_ThresholdGapChosenBound

/-! Explicit roster-guessing loss for an adaptive two-stage reduction. Only
supersets of the actual corrupted coalition contribute. -/
namespace Foundations.ThresholdGapRosterLoss
open SigabaNeo Cslib ThresholdGapPKEPort ThresholdGapChosen ThresholdGapChosenBound
open GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)

def number (N t c : ℕ) := ∑ r∈Finset.Ico c t,(N-c).choose (r-c)

theorem full_threshold_count (n : ℕ) : number n n 0+1=2^n := by
  simpa only [number,Nat.sub_zero,←Finset.range_eq_Ico,Finset.sum_range_succ,Nat.choose_self] using Nat.sum_range_choose n

theorem count (N t : ℕ) (L : Finset (Fin N)) :
    ((ThresholdGapRosterSum.sets N t).filter (L⊆·)).card=number N t L.card := by
  let s := (ThresholdGapRosterSum.sets N t).filter (L⊆·)
  have mapped : ∀ J∈s,J.card∈Finset.Ico L.card t := by
    intro J h
    obtain ⟨hj,hl⟩ := Finset.mem_filter.mp h
    exact Finset.mem_Ico.mpr ⟨Finset.card_le_card hl,(Finset.mem_filter.mp hj).2⟩
  change s.card=_
  rw [Finset.card_eq_sum_card_fiberwise mapped]
  apply Finset.sum_congr rfl
  intro r hr
  have hr' := Finset.mem_Ico.mp hr
  have fiber : s.filter (fun J => J.card=r)=((Finset.univ : Finset (Fin N)).powersetCard r).filter (L⊆·) := by
    ext J
    simp [s,ThresholdGapRosterSum.sets,Finset.mem_powersetCard]
    grind
  rw [fiber,Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ L) hr'.1]
  simp

theorem loss (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig) (k : ℕ)
    (L : Finset (Fin p.n)) (hL : L.card<p.t) (A : Policy p) (ε : ℝ) (hε : 0≤ε)
    (hc : PKE.Correct b E) (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (leg : Domain p b S)
    (priv : SecretSharing.Secure (Z:=words) (sp p) S)
    (bound : ∀ J : Finset (Fin p.n),L⊆J → J.card<p.t → ∀ j∉J,∀ side : Bool,
      |(ordinary p b S E k j J L side A false true).toReal-(ordinary p b S E k j J L side A true true).toReal|≤ε) :
    |((real p b S E L false A).map Prod.fst true).toReal-((real p b S E L true A).map Prod.fst true).toReal|≤
      (number p.n p.t L.card : ℝ)*(2*p.n*ε) := by
  apply (reduction p b S E k L hL A hc width leg priv).trans
  rw [←Finset.sum_filter]
  have c (J : Finset (Fin p.n)) (sub : L⊆J) (ht : J.card<p.t) (side : Bool) :
      charge p b S E k J L side A≤p.n*ε := by
    calc
      _ ≤ ∑ _j : Fin p.n,ε := by
        apply Finset.sum_le_sum
        intro j _
        by_cases h : j∈J
        · simpa [h] using hε
        · simpa [h] using bound J sub ht j h side
      _ = _ := by simp
  calc
    _ ≤ ∑ _J∈(ThresholdGapRosterSum.sets p.n p.t).filter (L⊆·),(2*p.n*ε) := by
      apply Finset.sum_le_sum
      intro J h
      obtain ⟨h,sub⟩ := Finset.mem_filter.mp h
      have ht := (Finset.mem_filter.mp h).2
      linarith [c J sub ht false,c J sub ht true]
    _ = _ := by simp [count]

end Foundations.ThresholdGapRosterLoss
