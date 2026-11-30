import Definitions.Def_Foundations_TokenWindow
/-! Boneh–Shoup §18.5.1, p. 736. Distinct retained codes must all come from the union of time windows that can overlap the current verification window. This gives a uniform allocation independent of the number of previous submissions. The proof includes slots clipped at the epoch. -/
namespace Foundations.ClockCache
variable {Y : Type} [DecidableEq Y]
def Valid (F : ℕ → Y) (c now : ℕ) (h : ClockOTP.History Y) : Prop :=
  (h.map Prod.snd).Nodup ∧ ∀ e ∈ h, e.1≤now ∧ ∃ j∈ClockOTP.window e.1 c,F j=e.2

theorem start (F : ℕ → Y) (c now : ℕ) : Valid F c now [] := by simp [Valid]
theorem advance (F : ℕ → Y) (c now t : ℕ) (h : ClockOTP.History Y) (v : Y)
    (valid : Valid F c now h) (hclock : now≤ClockOTP.slot t) :
    Valid F c (ClockOTP.slot t) (ClockOTP.check F t c h v).2 := by
  let i := ClockOTP.slot t
  let live := ClockOTP.prune i c h
  have sub : live.Sublist h := List.filter_sublist
  have nodup : (live.map Prod.snd).Nodup := valid.1.sublist (sub.map _)
  have good : ∀ e∈live, e.1≤ i ∧ ∃ j∈ClockOTP.window e.1 c,F j=e.2 := by
    intro e he
    have a := valid.2 e (sub.subset he)
    exact ⟨a.1.trans hclock,a.2⟩
  simp only [ClockOTP.check]
  split
  next yes =>
    obtain ⟨fresh,hit⟩ := Bool.and_eq_true_iff.mp yes
    have absent : v ∉ live.map Prod.snd := by
      intro hh
      obtain ⟨e,he,eq⟩ := List.mem_map.mp hh
      have used : live.any (fun e => decide (e.2=v))=true := List.any_eq_true.mpr ⟨e,he,by simp [eq]⟩
      change (!live.any (fun e => decide (e.2=v)))=true at fresh
      simp [used] at fresh
    constructor
    · exact List.nodup_cons.mpr ⟨absent,nodup⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨le_rfl,of_decide_eq_true hit⟩
      · exact good _ he
  next _ => exact ⟨nodup,good⟩

theorem capacity (F : ℕ → Y) (c now t : ℕ) (h : ClockOTP.History Y)
    (valid : Valid F c now h) (hclock : now≤ClockOTP.slot t) :
    (ClockOTP.prune (ClockOTP.slot t) c h).length ≤ 4*c+1 := by
  let i := ClockOTP.slot t
  let live := ClockOTP.prune i c h
  let interval := Finset.Icc (i-3*c) (i+c)
  have sub : live.Sublist h := List.filter_sublist
  have nodup : (live.map Prod.snd).Nodup := valid.1.sublist (sub.map _)
  have incl : (live.map Prod.snd).toFinset ⊆ interval.image F := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    obtain ⟨old,j,hj,eq⟩ := valid.2 e (sub.subset he)
    have hlim : i ≤ e.1+2*c := by simpa [ClockOTP.prune,live] using (List.mem_filter.mp he).2
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hj
    change now≤ i at hclock
    exact Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,eq⟩
  calc _ = (live.map Prod.snd).toFinset.card := by rw [List.toFinset_card_of_nodup nodup,List.length_map]
       _ ≤ (interval.image F).card := Finset.card_le_card incl
       _ ≤ interval.card := Finset.card_image_le
       _ ≤ _ := by simp [interval,Nat.card_Icc];omega

/-- Execute a sequence of submissions and carry the reference verifier state forward. -/
def run (F : ℕ → Y) (c : ℕ) : ClockOTP.History Y → List (ℕ × Y) → ClockOTP.History Y
  | h,[] => h
  | h,(t,v)::xs => run F c (ClockOTP.check F t c h v).2 xs
def Ordered {Y : Type} : ℕ → List (ℕ × Y) → ℕ → Prop
  | i,[],j => i≤j
  | i,(t,_)::xs,j => i≤ClockOTP.slot t ∧ Ordered (ClockOTP.slot t) xs j
theorem run_valid (F : ℕ → Y) (c : ℕ) (xs : List (ℕ × Y)) (i j : ℕ)
    (h : ClockOTP.History Y) (ok : Valid F c i h) (times : Ordered i xs j) :
    Valid F c j (run F c h xs) := by
  induction xs generalizing i h with
  | nil =>
    exact ⟨ok.1,fun e he => ⟨(ok.2 e he).1.trans times,(ok.2 e he).2⟩⟩
  | cons e xs ih =>
    exact ih _ _ (advance F c i e.1 h e.2 ok times.1) times.2

theorem scan_reachable (F : ℕ → List Bool) (w t c : ℕ) (xs : List (ℕ × List Bool)) (v : List Bool)
    (times : Ordered 0 xs (ClockOTP.slot t)) (hv : v.length=w) (hf : ∀ j,(F j).length=w) :
    let h := run F c [] xs
    let a := TokenWindow.padded (4*c+1) (TokenWindow.kept t c h)
    let b := TokenWindow.padded (2*c+1) (TokenWindow.expected F t c)
    (TokenWindow.machine w (4*c+1) (2*c+1)).run (v ++ TokenWindow.cells w a ++ TokenWindow.cells w b)
      = PMF.pure [(ClockOTP.check F t c h v).1] := by
  let h := run F c [] xs
  have val : Valid F c (ClockOTP.slot t) h := run_valid F c xs 0 _ [] (start ..) times
  apply TokenWindow.checked_window _ _ _ _ _ _ _ hv _ _ hf
  · simpa [TokenWindow.kept] using capacity F c (ClockOTP.slot t) t h val le_rfl
  · intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    have mem : e∈h := (List.mem_filter.mp he).1
    obtain ⟨j,_,eq⟩ := (val.2 e mem).2
    rw [← eq];exact hf j

end Foundations.ClockCache
