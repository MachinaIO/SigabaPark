import Definitions.Def_Foundations_EncodedPRFPrefixGame

/-! # A common extension block that removes prefix conflicts (Theorems 7.3 and 7.4)
For two messages only the first unshared position matters. For a list of messages,
any block absent from all of them gives a prefix-free set after extension. -/
namespace Foundations.HashExtensionBlock
open PrefixFreePRF
abbrev W := List Bool
abbrev Msg := List W

theorem obstruction (s t : Msg) (a : W) (h : ProperPrefix (s++[a]) (t++[a])) :
    ∃ hi : s.length < t.length, t[s.length] = a := by
  rcases h with ⟨hp,hn⟩
  have len := hp.length_le
  have ne (he : s.length=t.length) := hn (hp.eq_of_length (by simp [he]))
  simp at len
  have hi : s.length<t.length := lt_of_le_of_ne len ne
  have eq := hp.getElem (i := s.length) (by simp)
  refine ⟨hi,?_⟩
  simpa [List.getElem_append_left hi,List.getElem_append_right (Nat.le_refl s.length)]
    using eq.symm

def chooseBlock (n : ℕ) (s t : Msg) : W :=
  let v := if s.length ≤ t.length then t[s.length]? else s[t.length]?
  if v = some (List.replicate n false) then List.replicate n true else List.replicate n false

theorem length_choose (n : ℕ) (s t : Msg) : (chooseBlock n s t).length=n := by
  unfold chooseBlock; split <;> dsimp only <;> split <;> simp

theorem different (n : ℕ) (hn : 0<n) : List.replicate n true ≠ List.replicate n false := by
  cases n with
  | zero => contradiction
  | succ n => simp [List.replicate_succ]

theorem compatible (n : ℕ) (hn : 0<n) (s t : Msg) :
    let a := chooseBlock n s t
    ¬ ProperPrefix (s++[a]) (t++[a]) ∧ ¬ ProperPrefix (t++[a]) (s++[a]) := by
  dsimp only
  constructor
  · intro h
    obtain ⟨hi,eq⟩ := obstruction _ _ _ h
    unfold chooseBlock at eq
    rw [if_pos hi.le,List.getElem?_eq_getElem hi] at eq
    dsimp only at eq
    split at eq
    next hz => exact different n hn (eq.symm.trans (Option.some.inj hz))
    next hz => exact hz (congrArg some eq)
  · intro h
    obtain ⟨hi,eq⟩ := obstruction _ _ _ h
    unfold chooseBlock at eq
    rw [if_neg (by omega : ¬ s.length ≤ t.length),List.getElem?_eq_getElem hi] at eq
    dsimp only at eq
    split at eq
    next hz => exact different n hn (eq.symm.trans (Option.some.inj hz))
    next hz => exact hz (congrArg some eq)

theorem fresh_compatible (s t : Msg) (a : W) (ha : a ∉ t) : ¬ProperPrefix (s++[a]) (t++[a]) := by
  intro h
  obtain ⟨hi,eq⟩ := obstruction _ _ _ h
  exact ha (eq ▸ List.getElem_mem hi)

end Foundations.HashExtensionBlock
