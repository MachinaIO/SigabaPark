import Definitions.Def_Foundations_PrimeShamir

/-! Exercise 22.1 (p. 992): additive N-out-of-N and replicated 1-out-of-N
sharing. The additive sampler draws one independent prime-field pad per party
except the last. A missing pad absorbs any change of the secret. -/
namespace Foundations.PrimeShamirSpecial
open Cslib.Crypto.Protocols.SecretSharing Cslib.Probability.PMF
variable {q : ℕ} [Fact q.Prime]

def addShare {n : ℕ} (r : Fin n → ZMod q) (a : ZMod q) : Fin (n+1) → ZMod q :=
  Fin.lastCases (a-∑ i, r i) r

theorem sum_shares {n : ℕ} (r : Fin n → ZMod q) (a : ZMod q) :
    ∑ i, addShare r a i = a := by simp [Fin.sum_univ_castSucc,addShare]

noncomputable def additive (n : ℕ) : Scheme (ZMod q) (Fin n → ZMod q) (Fin (n+1)) (ZMod q) where
  gen := uniformOfFintype _
  share := addShare
  authorized J := J=Finset.univ
  authorized_mono := by intro s t h hs; subst s; exact Finset.univ_subset_iff.mp h
  reconstruct _ v := ∑ i, v i
  correct := by
    intro r a J h
    subst J
    simpa [Finset.sum_attach] using sum_shares r a
  view_indist := by
    intro J hj a b
    classical
    by_cases hlast : Fin.last n ∈ J
    · obtain ⟨i,hi⟩ : ∃ i : Fin n, i.castSucc ∉ J := by
        by_contra! h
        apply hj
        exact Finset.eq_univ_of_forall (Fin.lastCases hlast h)
      let δ : Fin n → ZMod q := Pi.single i (b-a)
      have hsum : ∑ j, δ j = b-a := by simp [δ,Pi.single_apply]
      have he (r : Fin n → ZMod q) (j : J) : addShare r a j = addShare (r+δ) b j := by
        obtain ⟨j,hj'⟩ := j
        induction j using Fin.lastCases with
        | last => simp [addShare,Finset.sum_add_distrib,hsum,Pi.add_def]; abel
        | cast j =>
          have hji : j ≠ i := fun h => hi (h ▸ hj')
          simp [addShare,δ,Pi.single_apply,hji,Ne.symm hji]
      unfold viewDistOf
      have ht := uniformOfFintype_map_equiv (Equiv.addRight δ)
      calc
        _ = (uniformOfFintype (Fin n → ZMod q)).map
            (fun r => fun j : J => addShare (r+δ) b j) := by congr 1; funext r j; exact he r j
        _ = _ := by
          conv_rhs => rw [← ht,PMF.map_comp]
          rfl
    · unfold viewDistOf
      congr 1
      funext r j
      obtain ⟨j,hj'⟩ := j
      induction j using Fin.lastCases with
      | last => contradiction
      | cast j => simp [addShare]

noncomputable def replicated (n : ℕ) : Scheme (ZMod q) Unit (Fin (n+1)) (ZMod q) where
  gen := PMF.pure ()
  share _ a _ := a
  authorized J := J.Nonempty
  authorized_mono := fun _ _ h hs => hs.mono h
  reconstruct J v := if h : J.Nonempty then v ⟨J.min' h,J.min'_mem h⟩ else 0
  correct := by intro r a J h; simp [h]
  view_indist := by
    intro J h a b
    unfold viewDistOf
    congr 1
    funext r i
    exact (h ⟨i,i.property⟩).elim

theorem replicated_shamir (n : ℕ) (hq : n+1<q)
    (r : Shamir.Randomness (PrimeShamir.params (t := 1) (by decide) (Nat.succ_le_succ (Nat.zero_le n)) hq))
    (a : ZMod q) (i : Fin (n+1)) :
    (PrimeShamir.scheme (t := 1) (by decide) (Nat.succ_le_succ (Nat.zero_le n)) hq).share r a i =
      (replicated n).share () a i := by
  have hd := Shamir.Polynomial.tailPolynomial_degree_lt (F := ZMod q) 0 r
  have hz : Shamir.Polynomial.tailPolynomial 0 r = 0 := by
    by_contra hn
    rw [Polynomial.degree_eq_natDegree hn] at hd
    exact (not_lt_of_ge (WithBot.coe_le_coe.mpr (Nat.zero_le _))) hd
  change (Shamir.Polynomial.sharingPolynomial a (Shamir.Polynomial.tailPolynomial 0 r)).eval _=a
  simp [hz,Shamir.Polynomial.sharingPolynomial_eval]

end Foundations.PrimeShamirSpecial
