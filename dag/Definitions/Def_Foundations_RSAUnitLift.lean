import Definitions.Def_Foundations_RSAUnitPrepare

/-! # Lossless reduction from unit RSA inversion to all-residue RSA inversion
Boneh–Shoup Theorem 10.5. The prime factor certificate used in correctness
does not occur in the inverter. Each machine bound includes the description
length and the worst-case clock of the compiled branch.
-/
set_option maxHeartbeats 2000000
namespace Foundations.RSAUnitLift
open SigabaNeo Cslib RSAUnitPrepare ShamirRoot RSAHashStages

theorem budget (rp : RSA.Params) (bs : Finset ℕ) (A : Machine) :
    (reduce rp bs A).M.cost ≤ overhead rp bs A.cost := by
  apply (reduce rp bs A).cost.trans
  simp only [reduce,overhead,branch,unit,first,ShamirRoot.seq,le_refl]



private theorem apply_conditional (u : Prop) [Decidable u] (answer response : PMF (List Bool)) (key : List Bool)
    (law : response = if u then answer else PMF.pure key) :
    response key = if u then answer key else 1 := by
  subst response
  by_cases h : u <;> simp [h]

private theorem game_law (rp : RSA.Params) (A M : Machine) (n x : ℕ)
    (law : let arg := RSA.rsaWord rp n (x^rp.e%n)
           M.run arg = if x.Coprime n then A.run arg else PMF.pure (RSA.natWord (2*rp.primeBits) x)) :
    RSAUnitAverage.gain rp M n x = if x.Coprime n then RSAUnitAverage.gain rp A n x else 1 :=
  apply_conditional (x.Coprime n) _ _ _ law

theorem point (rp : RSA.Params) (bs : Finset ℕ) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hbs : RSATDF.MRBasesNZ rp.primeBits bs) (ha : RSA.Admissible rp) (A : Machine) (p q x : ℕ)
    (hpq : (p,q) ∈ RSA.primePairs rp.primeBits rp.e) (hx : x<p*q) :
    RSAUnitAverage.gain rp (reduce rp bs A).M (p*q) x =
      if x.Coprime (p*q) then RSAUnitAverage.gain rp A (p*q) x else 1 := by
  exact game_law rp A (reduce rp bs A).M (p*q) x (execution rp bs A p q x ha hbs hb hpq hx)

theorem comparison (rp : RSA.Params) (bs : Finset ℕ) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hbs : RSATDF.MRBasesNZ rp.primeBits bs) (h : (RSA.primePairs rp.primeBits rp.e).Nonempty)
    (ha : RSA.Admissible rp) (A : Machine) :
    A.solveProb (RSAHashBridge.instances rp h) ≤ (reduce rp bs A).M.solveProb (RSA.rsaInstances rp) := by
  apply RSAUnitAverage.compare rp h A (reduce rp bs A).M
  · intro pq hpq x hx hu
    exact le_of_eq ((point rp bs hb hbs ha A pq.1 pq.2 x hpq hx).trans (if_pos hu)).symm
  · intro pq hpq x hx hu
    exact (point rp bs hb hbs ha A pq.1 pq.2 x hpq hx).trans (if_neg hu)

theorem security (rp : RSA.Params) (h : (RSA.primePairs rp.primeBits rp.e).Nonempty)
    (ha : RSA.Admissible rp) (A : Machine) :
    let bs := Finset.range (2^rp.primeBits)
    let B := (reduce rp bs A).M
    B.cost ≤ overhead rp bs A.cost ∧
    A.solveProb (RSAHashBridge.instances rp h) ≤ B.solveProb (RSA.rsaInstances rp) ∧
    ∀ k : ℕ, (∀ M : Machine, WinBits k M.cost (M.solveProb (RSA.rsaInstances rp))) →
      (2:ℝ)^k * A.solveProb (RSAHashBridge.instances rp h) ≤ overhead rp bs A.cost := by
  let bs := Finset.range (2^rp.primeBits)
  have hb (z) (hz : z∈bs) : z<2^(2*rp.primeBits) :=
    (Finset.mem_range.mp hz).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have cmp := comparison rp bs hb (all_bases _) h ha A
  refine ⟨budget rp bs A,cmp,fun k hard => ?_⟩
  exact (mul_le_mul_of_nonneg_left cmp (by positivity : (0:ℝ)≤2^k)).trans
    ((hard (reduce rp bs A).M).trans (by exact_mod_cast budget rp bs A))

end Foundations.RSAUnitLift
