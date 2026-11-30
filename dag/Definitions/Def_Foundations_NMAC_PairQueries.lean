import Definitions.Def_Foundations_NMAC_BoundedLaw

/-! # The two prefix-free queries used by the NMAC collision reduction -/

namespace Foundations.NMAC
open SigabaNeo Cslib

private theorem decode_query (xs : List (List Bool)) :
    decodeBy PrefixFreePRF.tupleEmb (encodeTuple xs) = some xs := by
  unfold decodeBy
  split
  · rename_i h
    exact congrArg some (PrefixFreePRF.tupleEmb.injective (Classical.choose_spec h))
  · rename_i h
    exact False.elim (h ⟨xs,rfl⟩)

theorem extB_length {x y : List (List Bool)} {n : ℕ}
    (hx : ∀ a ∈ x, a.length = n) (hy : ∀ a ∈ y, a.length = n) :
    (extB n x y).length = n := by
  unfold extB
  split <;> first | simp [hy _ (List.getElem_mem _)] | skip
  split <;> simp [hx _ (List.getElem_mem _)]

private theorem not_prefix_append {x y : List (List Bool)} {b : List Bool}
    (hy : ∀ a ∈ y, a ≠ []) (he : ∀ h : x.length < y.length, b = y[x.length].map not) :
    ¬ PrefixFreePRF.ProperPrefix (x ++ [b]) (y ++ [b]) := by
  rintro ⟨hp,hn⟩
  have hl := hp.length_le
  have lt : x.length < y.length := by
    have hh : (x ++ [b]).length ≠ (y ++ [b]).length := fun h => hn (hp.eq_of_length h)
    simp only [List.length_append,List.length_singleton] at hh hl
    omega
  have h := hp.getElem (i := x.length) (by simp)
  rw [List.getElem_append_right (by omega),List.getElem_append_left lt] at h
  simp only [Nat.sub_self,List.getElem_cons_zero] at h
  rw [he lt] at h
  have ne := hy _ (List.getElem_mem lt)
  cases hword : y[x.length] with
  | nil => exact ne hword
  | cons a as => rw [hword] at h; cases a <;> simp at h

theorem extB_prefixFree {x y : List (List Bool)} {n : ℕ} (hn : 1 ≤ n)
    (hx : ∀ a ∈ x, a.length = n) (hy : ∀ a ∈ y, a.length = n) :
    let b := extB n x y
    ¬ PrefixFreePRF.ProperPrefix (x ++ [b]) (y ++ [b]) ∧
      ¬ PrefixFreePRF.ProperPrefix (y ++ [b]) (x ++ [b]) := by
  constructor
  · apply not_prefix_append
    · rintro a ha rfl; have h : 0 = n := hy [] ha; omega
    · intro h; simp [extB,h]
  · apply not_prefix_append
    · rintro a ha rfl; have h : 0 = n := hx [] ha; omega
    · intro h; simp [extB,h,show ¬ x.length < y.length by omega]

/-- After two distinct, valid prefix-free queries, comparing the two replies
has exactly the independent fresh-answer comparison law. -/
theorem pf_compare (p : PrefixFreePRF.Params) (g : List (List Bool) → PMF (List Bool))
    (x y : List (List Bool)) (hx : x ≠ []) (hy : y ≠ []) (hvx : PrefixFreePRF.IsInput p x)
    (hvy : PrefixFreePRF.IsInput p y) (hne : x ≠ y)
    (hp : ¬ PrefixFreePRF.ProperPrefix x y) (hp' : ¬ PrefixFreePRF.ProperPrefix y x) :
    ((PrefixFreePRF.pfOracle p g (0,encodeTuple x) []).bind fun u =>
      (PrefixFreePRF.pfOracle p g (0,encodeTuple y) u.2).map fun v => [decide (u.1 = v.1)]) =
      (g x).bind fun u => (g y).map fun v => [decide (u = v)] := by
  classical
  simp [PrefixFreePRF.pfOracle,decode_query,hx,hy,hvx,hvy,hne,hp,hp',Function.comp_def,PMF.bind_map,PMF.map_comp]

theorem mu2_distinct (s k n ell s' : ℕ) (A : Machine 1) :
    ∀ z ∈ (mu2 s k n ell s' A).support, (z.2.map Prod.fst).Nodup := by
  apply PRFMAC.runWith_support_inv _ (fun st : VTab => (st.map Prod.fst).Nodup) _ _ [] (by simp)
  intro q st hs z hz
  unfold VarPRF.vlOracle at hz
  split at hz
  · split at hz
    · split at hz
      · rw [PMF.mem_support_pure_iff] at hz; subst z
        exact hs
      · rename_i hf
        obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
        rw [List.map_append,List.nodup_append]
        refine ⟨hs,by simp,?_⟩
        simp only [List.map_cons,List.map_nil,List.mem_singleton,forall_eq]
        intro a ha
        obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
        simpa using (List.find?_eq_none.mp hf e he)
    · rw [PMF.mem_support_pure_iff] at hz; subst z
      exact hs
  · rw [PMF.mem_support_pure_iff] at hz; subst z
    exact hs

noncomputable def pairExperiment (p : PrefixFreePRF.Params) (n : ℕ)
    (g : List (List Bool) → PMF (List Bool)) (st : VTab) (i j : ℕ) : PMF (List Bool) :=
  if h : i < j ∧ j < st.length then
    let x := st[i].1
    let y := st[j].1
    let b := extB n x y
    (PrefixFreePRF.pfOracle p g (0,encodeTuple (x ++ [b])) []).bind fun u =>
      (PrefixFreePRF.pfOracle p g (0,encodeTuple (y ++ [b])) u.2).map fun v => [decide (u.1 = v.1)]
  else PMF.pure [false]

theorem pairExperiment_eq (s k n ell s' : ℕ) (hn : 1 ≤ n) (A : Machine 1)
    (z) (hz : z ∈ (mu2 s k n ell s' A).support) (g) (i j : ℕ) :
    pairExperiment (p2 s k n ell s') n g z.2 i j = pairOut n g z.2 i j := by
  unfold pairExperiment pairOut
  split <;> rename_i h
  · dsimp only
    let x := z.2[i].1
    let y := z.2[j].1
    let b := extB n x y
    have inp := mu2_inputs s k n ell s' A z hz
    have hx : PrefixFreePRF.IsInput (pN s k n ell s') x := inp _ (List.getElem_mem _)
    have hy : PrefixFreePRF.IsInput (pN s k n ell s') y := inp _ (List.getElem_mem _)
    have hl : b.length = n := extB_length hx.2 hy.2
    have appendOK (a : List (List Bool)) (ha : PrefixFreePRF.IsInput (pN s k n ell s') a) :
        PrefixFreePRF.IsInput (p2 s k n ell s') (a ++ [b]) := by
      refine ⟨?_,?_⟩
      · change (a ++ [b]).length ≤ ell+1
        simpa using Nat.add_le_add_right (show a.length ≤ ell from ha.1) 1
      · intro w hw
        rcases List.mem_append.mp hw with hm | hm
        · exact ha.2 w hm
        · obtain rfl := List.mem_singleton.mp hm; exact hl
    have nd := mu2_distinct s k n ell s' A z hz
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem] at nd
    have hne : x ≠ y := by
      have hi := nd i j (by simpa using (by omega : i < z.2.length)) (by simpa using h.2) h.1
      intro eq
      apply hi
      exact (List.getElem_map Prod.fst).trans (eq.trans (List.getElem_map Prod.fst).symm)
    have hp := extB_prefixFree hn hx.2 hy.2
    exact pf_compare _ _ (x ++ [b]) (y ++ [b]) (by simp) (by simp) (appendOK x hx)
      (appendOK y hy) (fun eq => hne (List.append_cancel_right eq)) hp.1 hp.2
  · rfl

end Foundations.NMAC
