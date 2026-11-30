import Definitions.Def_Foundations_NMAC_PairMachine

/-! # Bounding the fresh-answer simulation table by the adversary clock -/
namespace Foundations.NMAC.Cap
open SigabaNeo Cslib

def Good (p : PrefixFreePRF.Params) (N : ℕ) (st : VTab) :=
  st.length ≤ N ∧ ∀ e ∈ st, PrefixFreePRF.IsInput p e.1 ∧ e.2.length = p.outLen

noncomputable def fresh (p : PrefixFreePRF.Params) :=
  VarPRF.vlOracle p fun _ => uniformWord p.outLen

noncomputable def oracle (p : PrefixFreePRF.Params) (N : ℕ) :
    Fin 1 × List Bool → StateT VTab PMF (List Bool) := fun q st =>
  if st.length < N then fresh p q st else PMF.pure ([],st)

private theorem support_fresh (p : PrefixFreePRF.Params) (q : Fin 1 × List Bool) (st : VTab)
    (y) (hy : y ∈ (fresh p q st).support) :
    (y.2 = st ∧ (y.1 = [] ∨ ∃ e ∈ st, y.1 = e.2)) ∨
      ∃ xs, y.2 = st ++ [(xs,y.1)] ∧ PrefixFreePRF.IsInput p xs ∧ y.1.length = p.outLen := by
  unfold fresh VarPRF.vlOracle at hy
  split at hy
  · rename_i xs _
    split at hy
    · rename_i hv
      split at hy
      · rename_i e he
        rw [PMF.mem_support_pure_iff] at hy
        subst y
        exact Or.inl ⟨rfl,Or.inr ⟨e,List.mem_of_find?_eq_some he,rfl⟩⟩
      · obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
        exact Or.inr ⟨xs,rfl,hv,BitString.length_of_mem_support_uniformList ha⟩
    · rw [PMF.mem_support_pure_iff] at hy
      subst y; exact Or.inl ⟨rfl,Or.inl rfl⟩
  · rw [PMF.mem_support_pure_iff] at hy
    subst y; exact Or.inl ⟨rfl,Or.inl rfl⟩

theorem good_step (p : PrefixFreePRF.Params) (N : ℕ) (q : Fin 1 × List Bool) (st : VTab)
    (hs : Good p N st) (y) (hy : y ∈ (oracle p N q st).support) :
    Good p N y.2 ∧ y.1.length ≤ p.outLen := by
  unfold oracle at hy
  split at hy
  · rename_i hcap
    rcases support_fresh p q st y hy with ⟨he,hout⟩ | ⟨xs,he,hv,hl⟩
    · refine ⟨he ▸ hs,?_⟩
      rcases hout with ht | ⟨e,hm,ht⟩
      · simp [ht]
      · rw [ht,(hs.2 e hm).2]
    · refine ⟨⟨by simp [he]; omega,?_⟩,hl.le⟩
      intro e hm
      rw [he,List.mem_append] at hm
      rcases hm with hm | hm
      · exact hs.2 e hm
      · obtain rfl := List.mem_singleton.mp hm; exact ⟨hv,hl⟩
  · rw [PMF.mem_support_pure_iff] at hy; subst y
    exact ⟨hs,Nat.zero_le _⟩

private theorem growth (p : PrefixFreePRF.Params) (q : Fin 1 × List Bool) (st : VTab) (y)
    (h : y ∈ (fresh p q st).support) : st.length ≤ y.2.length ∧ y.2.length ≤ st.length+1 := by
  rcases support_fresh p q st y h with ⟨he,_⟩ | ⟨xs,he,_,_⟩ <;> simp [he]

theorem run_eq (p : PrefixFreePRF.Params) (N : ℕ) (A : Machine 1) (pw : List Bool) (ht : A.time < N) :
    A.runWith (oracle p N) pw [] = A.runWith (fresh p) pw [] := by
  let G := fun st : VTab => st.length < N
  have hbad : ∀ q st, ¬ G st → ∀ y ∈ (oracle p N q st).support, ¬ G y.2 := by
    intro q st h y hy
    rw [oracle,if_neg h,PMF.mem_support_pure_iff] at hy; subst y; exact h
  have hbad' : ∀ q st, ¬ G st → ∀ y ∈ (fresh p q st).support, ¬ G y.2 := by
    intro q st h y hy
    exact fun le => h (lt_of_le_of_lt (growth p q st y hy).1 le)
  have same := PRFMAC.runWith_agree (oracle p N) (fresh p) G hbad hbad'
    (fun q st hs _ _ => by rw [oracle,if_pos hs]) (A.machine.runOracle A.time pw) []
  have fin (O : Fin 1 × List Bool → StateT VTab PMF (List Bool))
      (ho : ∀ q st y, y ∈ (O q st).support → y.2.length ≤ st.length+1) :
      ∀ y ∈ (A.runWith O pw []).support, G y.2 := by
    intro y hy
    have h := (GGM.final_mono O List.length (fun _ => True)
      (fun q st _ y hy => ⟨trivial,ho q st y hy⟩) A pw [] trivial y hy).2
    exact lt_of_le_of_lt (by simpa using h) ht
  have h1 := fin (oracle p N) (by
    intro q st y hy; unfold oracle at hy; split at hy
    · exact (growth p q st y hy).2
    · rw [PMF.mem_support_pure_iff] at hy; subst y; simp)
  have h2 := fin (fresh p) (fun q st y hy => (growth p q st y hy).2)
  ext y
  by_cases hy : G y.2
  · exact same y hy
  · rw [(PMF.apply_eq_zero_iff ..).mpr (fun ht => hy (h1 y ht)),
      (PMF.apply_eq_zero_iff ..).mpr (fun ht => hy (h2 y ht))]

end Foundations.NMAC.Cap
