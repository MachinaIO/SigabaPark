import Definitions.Def_Foundations_FiatShamirROMVoteBits

/-! Recovering the integer tally after aggregate decryption requires the
admissible tally range to fit into the order of the generator. -/
namespace Foundations.BallotTallyRange

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- Search ascending integer tallies, including the upper endpoint. -/
def recover (g u : G) (n : ℕ) : Option ℕ :=
  (List.range (n+1)).find? (fun k => decide (k • g = u))

theorem recover_unique {q : ℕ} (g : G) (ord : addOrderOf g=q) (n k : ℕ)
    (fit : n<q) (hk : k≤n) : recover g (k • g) n=some k := by
  classical
  unfold recover
  cases h : (List.range (n+1)).find? (fun i => decide (i • g=k • g)) with
  | none =>
    have no := List.find?_eq_none.mp h k (List.mem_range.mpr (by omega))
    simp at no
  | some i =>
    have hi := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have he : i • g=k • g := by simpa using (List.find?_some h)
    have u : i=k := nsmul_injOn_Iio_addOrderOf (x:=g)
      (show i<addOrderOf g by omega) (show k<addOrderOf g by omega) he
    rw [u]

theorem count_votes {q n : ℕ} [Fact q.Prime] [Module (ZMod q) G]
    (g : G) (ord : addOrderOf g=q) (small : n<q) (sk : ZMod q)
    (v e : Fin n → G) (r : Fin n → ZMod q) (vote : Fin n → Bool)
    (valid : ∀ i, ElGamalStatementSigma.opens g (r i) (if vote i then g else 0) (sk • g,v i,e i)) :
    recover g ((∑ i,e i)-sk • (∑ i,v i)) n = some (∑ i,(vote i).toNat) := by
  rw [FiatShamirROMVoteBits.tally g sk v e r vote valid]
  apply recover_unique g ord _ _ small
  calc
    _ ≤ ∑ _ : Fin n, 1 := Finset.sum_le_sum fun i _ => by cases vote i <;> decide
    _ = n := by simp

theorem necessary {q n : ℕ} (g : G) (ord : addOrderOf g=q) (pos : 0<q) (large : q≤n) :
    ¬ ∃ d : G → Option ℕ, ∀ k≤n, d (k • g)=some k := by
  rintro ⟨d,ok⟩
  have h₀ := ok 0 (Nat.zero_le _)
  have hq := ok q large
  rw [zero_nsmul] at h₀
  rw [←ord,addOrderOf_nsmul_eq_zero] at hq
  rw [h₀] at hq
  have := Option.some.inj hq
  omega

end Foundations.BallotTallyRange
