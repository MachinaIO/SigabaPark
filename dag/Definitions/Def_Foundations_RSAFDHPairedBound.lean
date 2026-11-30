import Definitions.Def_Foundations_RSAFDHPairedInverter

/-! # Randomized RSA-FDH reduction on restricted RSA tables
Boneh–Shoup Theorem 13.7 in the ideal signing-bit hybrid. The honest experiment
averages over both signing-bit and restricted-root tables. The public inverter
uses the matching law of accepted blinding factors. It is charged no factor
depending on the signing-query count, hash-query count, or message-space size. -/
namespace Foundations.RSAFDHPairedBound
open RevealInversion RSARevealResidues RSAFDHBranch RSAFDHPairedInverter RSARevealExperiment
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]

def honest (e : ℕ) (A : Forger I n) (t : ℕ) (xs : I × Bool → Z n) (bits : I → Bool) : ℕ :=
  ∑ j : I, if (branch (·^e) A (fun i b => xs (i,b)) t bits j).isSome then 1 else 0

def hidden (e : ℕ) (A : Forger I n) (t : ℕ) (xs : I × Bool → Z n) (bits : I → Bool) : ℕ :=
  ∑ j : I, if branch (·^e) A (fun i b => xs (i,b)) t bits j = some (!(bits j)) then 1 else 0

theorem atMostOne (e : ℕ) (A : Forger I n) (t : ℕ) (xs : I × Bool → Z n) (bits : I → Bool) :
    honest e A t xs bits ≤ 1 := by
  classical
  unfold honest branch
  cases hr : run A (fun i b => (xs (i,b))^e)
      (fun i => some (signed (fun i b => xs (i,b)) bits i)) t [] with
  | none => simp [hr]
  | some r =>
    obtain ⟨⟨i,b,x⟩,l⟩ := r
    apply le_trans (Finset.sum_le_sum (g := fun j => if i=j then (1:ℕ) else 0) ?_) (by simp)
    intro j _
    by_cases same : i=j <;> simp [hr,same] <;> split <;> decide

theorem half (e : ℕ) (A : Forger I n) (t : ℕ) (xs : I × Bool → Z n) :
    (∑ bits, honest e A t xs bits) = 2 * ∑ bits, hidden e A t xs bits := by
  classical
  unfold honest hidden
  rw [Finset.sum_comm,Finset.sum_comm (s := (Finset.univ : Finset (I → Bool))) (f := fun bits j =>
    if branch (·^e) A (fun i b => xs (i,b)) t bits j = some (!(bits j)) then (1:ℕ) else 0),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let B := fun bits => branch (·^e) A (fun i b => xs (i,b)) t bits j
  let point := fun bits : I → Bool => if B bits=some (!(bits j)) then (1:ℕ) else 0
  have eq := (RSAFDHBranch.flip j).sum_comp point
  have other (bits : I → Bool) : point (RSAFDHBranch.flip j bits) =
      if B bits=some (bits j) then 1 else 0 := by
    simp only [point,B,flipBranch]
    simp [RSAFDHBranch.flip]
  have pair (bits : I → Bool) : (if (B bits).isSome then (1:ℕ) else 0) =
      point bits + point (RSAFDHBranch.flip j bits) := by
    rw [other]
    cases hv : B bits with
    | none => simp [point,hv]
    | some v => cases hb : bits j <;> cases v <;> simp [point,hv,hb]
  change (∑ bits, if (B bits).isSome then (1:ℕ) else 0) = 2 * ∑ bits, point bits
  simp_rw [pair]
  rw [Finset.sum_add_distrib,eq,two_mul]

noncomputable def score (e : ℕ) (A : Forger I n) (t : ℕ) (bits : I → Bool) (y : Z n)
    (z : I × Bool → Z n) : ℕ :=
  if wins (·^e) y (invert e A bits t y z) then 1 else 0

theorem pointwise (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e) (A : Forger I n) (t : ℕ) (bits : I → Bool)
    (r : (Z n)ˣ) (z : I × Bool → Z n)
    (nz : ∀ v,exposed e ((r:Z n)^e) z (mark bits) v≠0) :
    hidden e A t (changeTable r (mark bits) z) bits ≤ score e A t bits ((r:Z n)^e) z := by
  classical
  let xs := changeTable r (mark bits) z
  have le : hidden e A t xs bits ≤ honest e A t xs bits := by
    apply Finset.sum_le_sum
    intro j _
    cases h : branch (·^e) A (fun i b => xs (i,b)) t bits j <;> simp [h] <;> split <;> decide
  by_cases hit : ∃ j, branch (·^e) A (fun i b => xs (i,b)) t bits j=some (!(bits j))
  · obtain ⟨j,hj⟩ := hit
    obtain ⟨v,hv,hpow⟩ := extraction p q e hp hq hne hn he hepos A bits t r z j nz hj
    simpa [score,wins,hv,hpow] using le.trans (atMostOne e A t xs bits)
  · have miss := not_exists.mp hit
    simp [hidden,show changeTable r (mark bits) z = xs from rfl,miss]

theorem counted {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]
    (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (he : e.Coprime ((p-1)*(q-1))) (hepos : 0<e) (A : Forger I n) (t : ℕ)
    (r : (Z n)ˣ) (Y : Finset (Z n)) (hY : 0∉Y) :
    (∑ xs : Roots (I × Bool) e Y, ∑ bits, honest e A t xs.val bits) ≤
      2 * ∑ bits : I → Bool, ∑ z : Blinders e Y ((r:Z n)^e) (mark bits),
        RSAFDHPairedBound.score e A t bits ((r:Z n)^e) z.val := by
  classical
  simp_rw [half]
  rw [← Finset.mul_sum,Finset.sum_comm]
  apply Nat.mul_le_mul_left
  apply Finset.sum_le_sum
  intro bits _
  let E := reindex e Y r (mark bits)
  rw [← E.sum_comp (fun xs => hidden e A t xs.val bits)]
  apply Finset.sum_le_sum
  intro z _
  apply pointwise p q e hp hq hne hn he hepos
  intro v hv
  exact hY (hv ▸ z.property v)

end Foundations.RSAFDHPairedBound
