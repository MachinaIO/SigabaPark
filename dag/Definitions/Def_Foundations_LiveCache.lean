import Definitions.Def_Foundations_CacheTransition
/-! Boneh–Shoup §18.5.1. The pruned-cache capacity bound also holds for the entire post-submission state because that state is a fixed point of pruning at the current slot. This removes the externally supplied record capacity from the machine correctness theorem. -/
namespace Foundations.LiveCache
abbrev Word := List Bool
theorem prune_fixed (F : ℕ → Word) (t c : ℕ) (h : ClockOTP.History Word) (v : Word) :
    ClockOTP.prune (ClockOTP.slot t) c (ClockOTP.check F t c h v).2=(ClockOTP.check F t c h v).2 := by
  have idem : ClockOTP.prune (ClockOTP.slot t) c (ClockOTP.prune (ClockOTP.slot t) c h)=ClockOTP.prune (ClockOTP.slot t) c h := by
    simp [ClockOTP.prune,List.filter_filter]
  simp only [ClockOTP.check];split
  · simp [ClockOTP.prune] at idem ⊢
  · exact idem

theorem size_after (F : ℕ → Word) (c i t : ℕ) (h : ClockOTP.History Word) (v : Word)
    (ok : ClockCache.Valid F c i h) (order : i≤ClockOTP.slot t) :
    (ClockOTP.check F t c h v).2.length ≤ 4*c+1 := by
  have z := ClockCache.capacity F c (ClockOTP.slot t) t _ (ClockCache.advance F c i t h v ok order) le_rfl
  rwa [prune_fixed] at z

theorem reachable_size (F : ℕ → Word) (c i j : ℕ) (xs : List (ℕ × Word)) (h : ClockOTP.History Word)
    (ok : ClockCache.Valid F c i h) (cap : h.length≤4*c+1) (order : ClockCache.Ordered i xs j) :
    (ClockCache.run F c h xs).length ≤ 4*c+1 := by
  induction xs generalizing i h with
  | nil => exact cap
  | cons e xs ih =>
    exact ih _ _ (ClockCache.advance F c i e.1 h e.2 ok order.1) (size_after F c i e.1 h e.2 ok order.1) order.2

theorem reachable (F : ℕ → Word) (w m c t : ℕ) (xs : List (ℕ × Word)) (v : Word)
    (clock : ClockCache.Ordered 0 xs (ClockOTP.slot t)) (fits : ClockOTP.slot t<2^w)
    (width : ∀ j,(F j).length=m) (hv : v.length=m) :
    let h := ClockCache.run F c [] xs
    (CacheTransition.machine w m c (4*c+1)).run ((ClockOTP.check F t c h v).1 ::
      (SigabaNeo.Lattices.Algo.toBits w (ClockOTP.slot t) ++ v ++ CacheTransition.records w h)) =
      PMF.pure (CacheTransition.records w (ClockOTP.check F t c h v).2) := by
  dsimp only
  let h := ClockCache.run F c [] xs
  have ok := ClockCache.run_valid F c xs 0 (ClockOTP.slot t) [] (ClockCache.start ..) clock
  have cap := reachable_size F c 0 (ClockOTP.slot t) xs [] (ClockCache.start ..) (by simp) clock
  rw [CacheTransition.law w m c (4*c+1) (ClockOTP.slot t) (ClockOTP.check F t c h v).1 v h fits hv cap (by
    intro e he
    obtain ⟨j,_,eq⟩ := (ok.2 e he).2
    rw [←eq];exact width j) (fun e he => (ok.2 e he).1)]
  simp only [ClockOTP.check];split <;> rfl
end Foundations.LiveCache
