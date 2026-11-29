import Definitions.Def_Foundations_Impl_MerkleTree

open SigabaNeo Foundations Foundations.MerkleTree

/-- Equal steps with siblings of equal length come from equal children. -/
private theorem up_inj (b : Bool) (z z' s s' : List Bool) (hs : s.length = s'.length)
    (h : up b z s = up b z' s') : z = z' := by
  cases b
  · exact (List.append_inj' h hs).1
  · exact (List.append_inj h hs).2

/-- The two climbs from heights `l`: either they agree all along (no differing inputs, equal
starting values) or the topmost differing inputs collide. -/
private theorem core (g : List Bool → List Bool) (t : ℕ)
    (hf : ∀ w : List Bool, w.length = 2 * t → (g w).length = t) (j : ℕ) :
    ∀ (ss ss' : List (List Bool)) (l : ℕ) (z z' : List Bool), ss.length = ss'.length →
      z.length = t → z'.length = t → (∀ s ∈ ss, s.length = t) → (∀ s ∈ ss', s.length = t) →
      climb g j l z ss = climb g j l z' ss' →
      (lastDiff (climbInputs g j l z ss) (climbInputs g j l z' ss') = none ∧ z = z') ∨
        ∃ u v : List Bool, lastDiff (climbInputs g j l z ss) (climbInputs g j l z' ss') =
          some (u, v) ∧ u ≠ v ∧ u.length = 2 * t ∧ v.length = 2 * t ∧ g u = g v
  | [], [], _, z, z', _, _, _, _, _, h => Or.inl ⟨rfl, h⟩
  | [], _ :: _, _, _, _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _, _, _, _ => by simp at hl
  | s :: ss, s' :: ss', l, z, z', hl, hz, hz', hs, hs', h => by
    have hs0 : s.length = t := hs s (by simp)
    have hs0' : s'.length = t := hs' s' (by simp)
    have hu : (up (j.testBit l) z s).length = 2 * t := by
      unfold up; split_ifs <;> simp <;> omega
    have hu' : (up (j.testBit l) z' s').length = 2 * t := by
      unfold up; split_ifs <;> simp <;> omega
    simp only [climb] at h
    have ih := core g t hf j ss ss' (l + 1) _ _ (by simpa using hl) (hf _ hu) (hf _ hu')
      (fun s hm => hs s (by simp [hm])) (fun s hm => hs' s (by simp [hm])) h
    simp only [climbInputs, lastDiff]
    rcases ih with ⟨hn, he⟩ | ⟨u, v, hd, huv, hlu, hlv, hg⟩
    · rw [hn]
      simp only
      by_cases heq : up (j.testBit l) z s = up (j.testBit l) z' s'
      · left
        rw [if_pos heq]
        exact ⟨rfl, up_inj _ _ _ _ _ (by rw [hs0, hs0']) heq⟩
      · right
        rw [if_neg heq]
        exact ⟨_, _, rfl, heq, hu, hu', he⟩
    · right
      rw [hd]
      exact ⟨u, v, rfl, huv, hlu, hlv, hg⟩

theorem solution (q : MerkleTree.Params) (g : List Bool → List Bool)
    (hf : ∀ w : List Bool, (w.length = q.itemLen ∨ w.length = 2 * q.digestLen) →
      (g w).length = q.digestLen)
    (j : ℕ) (x x' : List Bool) (ss ss' : List (List Bool)) (hx : x.length = q.itemLen)
    (hx' : x'.length = q.itemLen) (hne : x ≠ x') (hlen : ss.length = ss'.length)
    (hs : ∀ s ∈ ss, s.length = q.digestLen) (hs' : ∀ s ∈ ss', s.length = q.digestLen)
    (hroot : MerkleTree.climb g j 0 (g x) ss = MerkleTree.climb g j 0 (g x') ss') :
    ∃ u v : List Bool, MerkleTree.extract g j x x' ss ss' = some (u, v) ∧ u ≠ v ∧
      (u.length = q.itemLen ∨ u.length = 2 * q.digestLen) ∧
      (v.length = q.itemLen ∨ v.length = 2 * q.digestLen) ∧ g u = g v := by
  have h := core g q.digestLen (fun w hw => hf w (Or.inr hw)) j ss ss' 0 (g x) (g x') hlen
    (hf x (Or.inl hx)) (hf x' (Or.inl hx')) hs hs' hroot
  unfold extract
  simp only [lastDiff]
  rcases h with ⟨hn, he⟩ | ⟨u, v, hd, huv, hlu, hlv, hg⟩
  · rw [hn]
    simp only
    rw [if_neg hne]
    exact ⟨x, x', rfl, hne, Or.inl hx, Or.inl hx', he⟩
  · rw [hd]
    exact ⟨u, v, rfl, huv, Or.inr hlu, Or.inr hlv, hg⟩
