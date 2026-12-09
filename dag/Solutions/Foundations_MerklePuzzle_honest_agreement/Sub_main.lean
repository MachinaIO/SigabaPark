import Definitions.Def_Foundations_MerklePuzzle

open Foundations.MerklePuzzle

theorem solution
    {K M I : Type} [Fintype K] [DecidableEq M] (E : K → Equiv.Perm M) (zero : M)
    (label secret : I → M) (key : I → K) (perm : Equiv.Perm I) (j : I) :
    let p := publicPuzzle E zero label secret key perm j
    bob E zero p = some (label (perm j), secret (perm j)) ↔
      ∀ k, (E k).symm p.2.2 = zero → k = key (perm j) := by
  dsimp only
  let p := publicPuzzle E zero label secret key perm j
  have mem : key (perm j) ∈ candidates E zero p.2.2 := by
    simp [p,candidates,publicPuzzle,puzzle]
  have iffmem (k : K) : k ∈ candidates E zero p.2.2 ↔ (E k).symm p.2.2 = zero := by
    simp [candidates]
  change (bob E zero p = _) ↔ _
  constructor
  · intro h k hk
    unfold bob at h
    split at h
    next w hw =>
      have single := Multiset.toList_eq_singleton_iff.mp hw
      have sub (a : K) (ha : a ∈ candidates E zero p.2.2) : a = w := by
        change a ∈ (candidates E zero p.2.2).val at ha
        simpa [single] using ha
      exact (sub k ((iffmem k).2 hk)).trans (sub _ mem).symm
    next => contradiction
  · intro h
    have one : (candidates E zero p.2.2).val = {key (perm j)} := by
      apply (Multiset.Nodup.ext (Finset.nodup _) (Multiset.nodup_singleton _)).2
      intro k
      change (k ∈ candidates E zero p.2.2) ↔ _
      simp only [Multiset.mem_singleton]
      exact ⟨fun hk => h k ((iffmem k).1 hk), fun eq => eq ▸ mem⟩
    rw [bob,one,Multiset.toList_singleton]; simp [p,publicPuzzle,puzzle]
