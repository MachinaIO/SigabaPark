import Definitions.Def_Foundations_FSElGamalResponse

/-! # Accepted signed ElGamal ciphertexts at previously unqueried addresses
At a fixed batch request the proofs are already fixed. For a nonidentity first
ciphertext component a fixed commitment and response accept at most one challenge.
Even when several ciphertexts share an address, the chance of any such acceptance
at a fresh coordinate is at most the batch size divided by the challenge-space size.
The identity component decrypts publicly. -/
namespace Foundations.FSElGamalUnqueried
open Cslib SigabaNeo ROM SigmaProtocol DLog SchnorrM.SchnorrImpl
open scoped ENNReal

variable (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (coins : ℕ) (cap : 2^p.chalLen ≤ P.q)
include hv cap

theorem unique (v : Schnorr.Stmt P) (t z c d : Word) (ne : (v.val : ZMod P.p)≠1)
    (hc : IsChal p c) (hd : IsChal p d)
    (a : Accepting (R:=Schnorr.rel P) p (impl P p coins) v t c z)
    (b : Accepting (R:=Schnorr.rel P) p (impl P p coins) v t d z) : c=d := by
  letI := Schnorr.fact_q hv
  letI := Schnorr.fact_p hv
  rw [(laws p coins hv cap).verify v t c z hc] at a
  rw [(laws p coins hv cap).verify v t d z hd] at b
  obtain ⟨i,j,hi,hj,rfl,rfl,h⟩ := a
  obtain ⟨i',j',hi',hj',zi,tj,h'⟩ := b
  obtain rfl := Schnorr.grp_inj P hj hj' tj
  obtain rfl := Schnorr.sc_inj P hi hi' zi
  have nz : (j : ZMod P.p)≠0 := by
    intro zero; rw [zero,zero_mul] at h
    exact pow_ne_zero _ (Schnorr.gen_ne_zero hv) h
  have same := mul_left_cancel₀ nz (h.symm.trans h')
  obtain ⟨α,hy⟩ := Schnorr.stmt_cast v
  have nzα : (α : ZMod P.q)≠0 := by
    intro eq
    apply ne
    simpa [hy] using (Schnorr.gen_pow_eq_iff hv α 0).mpr (by simpa using eq)
  rw [hy,← pow_mul,← pow_mul,Schnorr.gen_pow_eq_iff hv,Nat.cast_mul,Nat.cast_mul] at same
  have co := mul_left_cancel₀ nzα same
  rw [ZMod.natCast_eq_natCast_iff'] at co
  have h1 := Schnorr.cval_lt c; have h2 := Schnorr.cval_lt d
  rw [hc] at h1; rw [hd] at h2
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at co
  exact Schnorr.cval_inj c d (hc.trans hd.symm) co

theorem rare (v : Schnorr.Stmt P) (t z : Word) (ne : (v.val : ZMod P.p)≠1) :
    (uniformWord p.chalLen).toOuterMeasure {c | IsChal p c ∧
      Accepting (R:=Schnorr.rel P) p (impl P p coins) v t c z} ≤ 1/2^p.chalLen := by
  by_cases ex : ∃ c, IsChal p c ∧ Accepting (R:=Schnorr.rel P) p (impl P p coins) v t c z
  · obtain ⟨c,hc,acc⟩ := ex
    apply le_trans ((uniformWord p.chalLen).toOuterMeasure.mono (s₂:={c}) ?_)
    · change (uniformWord p.chalLen).toOuterMeasure {c} ≤ _
      rw [PMF.toOuterMeasure_apply_singleton];exact BitString.uniformList_apply_le _ _
    · intro d hd;exact unique P hv p coins cap v t z d c ne hd.1 hc hd.2 acc
  · push Not at ex
    rw [show {c | IsChal p c ∧ Accepting (R:=Schnorr.rel P) p (impl P p coins) v t c z}=∅ by
      ext c; simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]; exact fun h => ex c h.1 h.2]
    simp

omit hv cap in
theorem identity_decrypt (secret : ℕ) (f : FSElGamalBatch.Fork P) (unit : (f.v.val : ZMod P.p)=1) :
    FSElGamalBatch.decrypt P secret f=f.e := by simp [FSElGamalBatch.decrypt,unit]

omit hv cap in
theorem batch {m : ℕ} (μ : PMF (Fin m → Word)) (v : Fin m → Schnorr.Stmt P) (t z : Fin m → Word)
    (fresh : ∀ i, μ.map (fun r => r i)=uniformWord p.chalLen) (valid : P.Valid) (fit : 2^p.chalLen≤P.q) :
    μ.toOuterMeasure {r | ∃ i, ((v i).val : ZMod P.p) ≠ 1 ∧ IsChal p (r i) ∧
      Accepting (R:=Schnorr.rel P) p (impl P p coins) (v i) (t i) (r i) (z i)} ≤ m*(1/2^p.chalLen) := by
  let E := fun i : Fin m => {c : Word | ((v i).val : ZMod P.p)≠1 ∧ IsChal p c ∧
      Accepting (R:=Schnorr.rel P) p (impl P p coins) (v i) (t i) c (z i)}
  change μ.toOuterMeasure {r | ∃ i, r i ∈ E i} ≤ _
  rw [show {r : Fin m → Word | ∃ i, r i ∈ E i}=⋃ i, ((fun r => r i) ⁻¹' E i) by ext; simp]
  apply (MeasureTheory.measure_iUnion_le _).trans
  rw [tsum_fintype]
  calc _ ≤ ∑ _i : Fin m, (1:ℝ≥0∞)/2^p.chalLen := by
          apply Finset.sum_le_sum;intro i _
          rw [← PMF.toOuterMeasure_map_apply,fresh]
          by_cases ne : ((v i).val : ZMod P.p)=1
          · simp [E,ne]
          · simpa [E,ne] using rare P valid p coins fit (v i) (t i) (z i) ne
       _ = _ := by simp
end Foundations.FSElGamalUnqueried
