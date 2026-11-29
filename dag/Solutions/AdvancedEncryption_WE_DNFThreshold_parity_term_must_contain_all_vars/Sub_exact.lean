import Definitions.Def_WE_DNFThreshold

open AdvancedEncryption.WE.DNFThreshold

private lemma foldl_xor_not_init {n : ℕ} (f : Fin n → Bool) (l : List (Fin n)) (init : Bool) :
    l.foldl (fun acc j => xor acc (f j)) (!init) =
      !(l.foldl (fun acc j => xor acc (f j)) init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    have hstep : xor (!init) (f a) = !(xor init (f a)) := by
      cases init <;> cases f a <;> rfl
    rw [hstep, ih]

private lemma foldl_xor_eq_of_not_mem {n : ℕ} (x : Fin n → Bool) (i : Fin n)
    (l : List (Fin n)) (init : Bool) (hnot : i ∉ l) :
    l.foldl (fun acc j => xor acc (if j = i then !x i else x j)) init =
      l.foldl (fun acc j => xor acc (x j)) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    have ha : a ≠ i := by
      intro heq
      apply hnot
      subst heq
      simp
    have htl : i ∉ tl := by
      intro hmem
      exact hnot (List.mem_cons_of_mem a hmem)
    rw [if_neg ha]
    exact ih (xor init (x a)) htl

private lemma foldl_xor_flip_of_nodup {n : ℕ} (x : Fin n → Bool) (i : Fin n)
    (l : List (Fin n)) (init : Bool) (hnodup : l.Nodup) (hmem : i ∈ l) :
    l.foldl (fun acc j => xor acc (if j = i then !x i else x j)) init =
      !(l.foldl (fun acc j => xor acc (x j)) init) := by
  induction l generalizing init with
  | nil =>
    cases hmem
  | cons a tl ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨ha_not_tl, htl_nodup⟩ := hnodup
    simp only [List.foldl_cons]
    by_cases hai : a = i
    · subst hai
      rw [if_pos rfl]
      have hstep : xor init (!x a) = !(xor init (x a)) := by
        cases init <;> cases x a <;> rfl
      rw [hstep, foldl_xor_eq_of_not_mem x a tl _ ha_not_tl, foldl_xor_not_init]
    · rw [if_neg hai]
      have hi_tl : i ∈ tl := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact False.elim (hai rfl)
        · exact h
      exact ih (xor init (x a)) htl_nodup hi_tl

private lemma parity_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    parity (fun j => if j = i then !x i else x j) = !(parity x) := by
  unfold parity
  exact foldl_xor_flip_of_nodup x i (List.finRange n) false
    (List.nodup_finRange n) (List.mem_finRange i)

theorem solution
    (n : ℕ) (φ : DNF n) (t : Term n) (x : Fin n → Bool)
    (hφ : ∀ y : Fin n → Bool, evalDNF φ y = parity y)
    (ht : t ∈ φ) (hx : evalTerm t x = true) :
    isCompleteTerm t := by
  intro i
  by_contra hmissing
  let x' : Fin n → Bool := fun j => if j = i then !x i else x j
  have hx' : evalTerm t x' = true := by
    unfold evalTerm at hx ⊢
    rw [List.all_eq_true] at hx ⊢
    intro lit hlit
    have hneq : lit.1 ≠ i := by
      intro heq
      apply hmissing
      cases lit with
      | mk j b =>
        dsimp at heq
        subst heq
        exact ⟨b, hlit⟩
    dsimp only [x']
    rw [if_neg hneq]
    exact hx lit hlit
  have hdnf_x : evalDNF φ x = true := by
    unfold evalDNF
    exact List.any_eq_true.mpr ⟨t, ht, hx⟩
  have hdnf_x' : evalDNF φ x' = true := by
    unfold evalDNF
    exact List.any_eq_true.mpr ⟨t, ht, hx'⟩
  have hpar_x : parity x = true := by
    rw [← hφ x, hdnf_x]
  have hpar_x' : parity x' = true := by
    rw [← hφ x', hdnf_x']
  have hflip : parity x' = !(parity x) := parity_flip x i
  rw [hpar_x, hpar_x'] at hflip
  exact Bool.noConfusion hflip
