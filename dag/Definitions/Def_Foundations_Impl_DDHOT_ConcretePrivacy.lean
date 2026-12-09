import Definitions.Def_Foundations_Impl_DDHOT_WrapperCost
import Definitions.Def_Foundations_Impl_DDHOT_Machine

/-! # Sender privacy of the compiled DDH bit OT protocol -/
open SigabaNeo Foundations Foundations.DDHOT

private theorem sender_of_bounded_wrappers (P : DLog.ZpParams) (secBits t k F : ℕ)
    (I : Impl OT.sig) (hv : P.Valid) (h : Laws P secBits t I) (hk : DLog.ddh.HardAt P k)
    (wrap : ∀ (σ i j : Bool) (A : Machine), ∃ B : Machine,
      WrapperLaw P t σ i j A B ∧ B.cost ≤ F * A.cost)
    (hcost : 2^(secBits + 6) * F ≤ 2^k)
    (hcoins : 2^(secBits + 8) * P.q^2 ≤ 2^(2*t)) :
    OT.SenderPrivate (params secBits t) I := by
  letI : NeZero P.q := ⟨hv.2.1.ne_zero⟩
  intro σ m n m' n' hm hn hm' hn' heq A
  change m.length = 1 at hm
  change n.length = 1 at hn
  change m'.length = 1 at hm'
  change n'.length = 1 at hn'
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hm
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hn
  obtain ⟨i', rfl⟩ := List.length_eq_one_iff.mp hm'
  obtain ⟨j', rfl⟩ := List.length_eq_one_iff.mp hn'
  obtain ⟨B, hB, cB⟩ := wrap σ i j A
  obtain ⟨C, hC, cC⟩ := wrap σ i' j' A
  let x := A.acceptProb (OT.receiverView (params secBits t) I [i] [j] σ)
  let y := A.acceptProb (OT.receiverView (params secBits t) I [i'] [j'] σ)
  let b := B.acceptProb P.desc.ddhReal
  let c := C.acceptProb P.desc.ddhReal
  let z := B.acceptProb P.desc.ddhIdeal
  let ε := (P.q : ℝ) / 2^t
  have same : (if σ then j else i) = (if σ then j' else i') := by
    cases σ <;> simpa using heq
  have eqz : C.acceptProb P.desc.ddhIdeal = z := by
    unfold z Machine.acceptProb
    rw [ideal_same P t σ i' j' i j same.symm A C B hC hB]
  have e1 : |x-b| ≤ 2*ε := actual_close P hv secBits t I h σ i j A B hB
  have e2 : |y-c| ≤ 2*ε := actual_close P hv secBits t I h σ i' j' A C hC
  have v1 : (b-z)^2 ≤ A.cost * ((F : ℝ)/2^k) :=
    ElGamal.sq_le_of_hard (hk B) cB
  have v2 : (c-z)^2 ≤ A.cost * ((F : ℝ)/2^k) := by
    rw [← eqz]; exact ElGamal.sq_le_of_hard (hk C) cC
  have tri : |x-y| ≤ |b-z| + |c-z| + 4*ε := by
    linarith [abs_sub_le x b y, abs_sub_le b z y, abs_sub_le z c y,
      abs_sub_comm z c, abs_sub_comm c y]
  have bound := pow_le_pow_left₀ (abs_nonneg (x-y)) tri 2
  rw [sq_abs] at bound
  have cs := ElGamal.sq_sum_six_le |b-z| |c-z| (4*ε) 0 0 0
  simp only [add_zero, sq_abs, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at cs
  have d : (x-y)^2 ≤ 6*(2*(A.cost * ((F:ℝ)/2^k)) + 16*ε^2) := by nlinarith
  have ha : (1:ℝ) ≤ A.cost := by exact_mod_cast A.one_le_cost
  have hf : (2:ℝ)^(secBits+6) * F ≤ 2^k := by exact_mod_cast hcost
  have hf' : (2:ℝ)^secBits * ((F:ℝ)/2^k) ≤ 1/64 := by
    rw [pow_add] at hf
    field_simp
    linarith
  have hq : (2:ℝ)^(secBits+8) * P.q^2 ≤ 2^(2*t) := by exact_mod_cast hcoins
  have hq' : (2:ℝ)^secBits * ε^2 ≤ 1/256 := by
    rw [pow_add, mul_comm 2 t, pow_mul] at hq
    dsimp [ε]; field_simp; linarith
  change (2:ℝ)^secBits * (x-y)^2 ≤ A.cost
  have hd := mul_le_mul_of_nonneg_left d (show (0:ℝ) ≤ 2^secBits by positivity)
  have hfA := mul_le_mul_of_nonneg_left hf' (show (0:ℝ) ≤ A.cost by positivity)
  nlinarith

theorem Foundations.DDHOT.Tape.sender_private_of_laws_uniform : ∃ K d : ℕ, 0 < K ∧ ∀ (P : DLog.ZpParams) (secBits t k : ℕ)
    (I : Impl OT.sig), P.Valid → Laws P secBits t I → DLog.ddh.HardAt P k →
    2 ^ (secBits + 6) * K * (P.width + secBits + t + 1)^d ≤ 2^k →
    2 ^ (secBits + 8) * P.q^2 ≤ 2^(2*t) → OT.SenderPrivate (params secBits t) I := by
  obtain ⟨K,d,hK,wrap⟩ := DDHOT.Tape.wrapper_bound
  refine ⟨K,d,hK,?_⟩
  intro P secBits t k I hv laws hk hc hs
  apply sender_of_bounded_wrappers P secBits t k (K*(P.width+t+1)^d) I hv laws hk (wrap P hv t) _ hs
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)).trans hc

/-- The concrete four-machine protocol satisfies the existing sender-privacy game. -/
theorem Foundations.DDHOT.Tape.sender_private_concrete :
    ∃ K d : ℕ, 0 < K ∧ ∀ (P : DLog.ZpParams) (secBits t k : ℕ),
      P.Valid → DLog.ddh.HardAt P k →
      2 ^ (secBits + 6) * K * (P.width + secBits + t + 1)^d ≤ 2^k →
      2 ^ (secBits + 8) * P.q^2 ≤ 2^(2*t) →
      OT.SenderPrivate (params secBits t) (implementation P secBits t) := by
  obtain ⟨K,d,hK,h⟩ := sender_private_of_laws_uniform
  exact ⟨K,d,hK,fun P secBits t k hv =>
    h P secBits t k _ hv (laws_implementation P hv secBits t)⟩
