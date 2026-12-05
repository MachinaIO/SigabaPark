import Definitions.Def_Foundations_GaloisFieldCertificate
import Mathlib.FieldTheory.Finite.Extension

/-! Section 9.7. Irreducibility, field cardinality and the polynomial-basis
coordinates of the exact GHASH modulus, using the checked Frobenius witnesses. -/
namespace Foundations.GaloisConcreteField
open Polynomial Cslib GaloisPolynomial GaloisFieldCertificate
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
theorem lowDegree : (X^7+X^2+X+1 : (ZMod 2)[X]).natDegree ≤ 7 := by
  compute_degree

theorem degree : modulus.natDegree=128 := by
  unfold modulus polynomial
  rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
  simpa using (lt_of_le_of_lt lowDegree (by decide : 7<128))

theorem monic : modulus.Monic := by
  apply monic_X_pow_sub
  exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast lt_of_le_of_lt lowDegree (by decide : 7<128))

private theorem divides_iff (g : (ZMod 2)[X]) (n : ℕ) :
    g ∣ X^(2^n)-X ↔ (AdjoinRoot.root g)^(2^n)-AdjoinRoot.root g=0 := by
  rw [← AdjoinRoot.mk_eq_zero,map_sub,map_pow,AdjoinRoot.mk_X]

private theorem factors (g : (ZMod 2)[X]) (hi : Irreducible g) (n : ℕ) :
    g.natDegree ∣ n ↔ g ∣ X^(2^n)-X := by
  have hc : Nat.card (ZMod 2)=2 := by simp
  simpa only [hc] using (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=n))

private theorem proper (n : ℕ) (hd : n ∣ 128) (hlt : n<128) : n ∣ 64 := by
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two (m:=7)).mp hd
  change 2^j ∣ 2^6
  apply pow_dvd_pow 2
  by_contra! h
  have : j=7 := by omega
  subst j
  exact (by decide : ¬ 2^7<128) hlt

private theorem no64 (g : (ZMod 2)[X]) (hi : Irreducible g) (hg : g ∣ modulus)
    (n : ℕ) (hz : (AdjoinRoot.root g)^(2^n)-AdjoinRoot.root g=0)
    (hu : (theta^(2^n)-theta)*GaloisFrobenius.elt inverseWitness = 1) : False := by
  letI : Fact (Irreducible g) := ⟨hi⟩
  let q := AdjoinRoot.map (RingHom.id (ZMod 2)) modulus g (by simpa using hg)
  have hv := congrArg q hu
  change q ((theta^(2^n)-theta)*GaloisFrobenius.elt inverseWitness)=q 1 at hv
  rw [map_mul,map_sub,map_pow,map_one,show q theta=AdjoinRoot.root g by apply AdjoinRoot.map_root,
    hz,zero_mul] at hv
  exact zero_ne_one hv

theorem irreducible : Irreducible modulus := by
  have hu : ¬IsUnit modulus := fun h => by have := natDegree_eq_zero_of_isUnit h; have := degree; omega
  obtain ⟨g,hi,hg⟩ := WfDvdMonoid.exists_irreducible_factor hu monic.ne_zero
  apply (associated_of_dvd_of_natDegree_le hg monic.ne_zero ?_).irreducible hi
  by_contra! hlt
  rw [degree] at hlt
  have hmod := (divides_iff modulus 128).mpr (sub_eq_zero.mpr full)
  have hd := (factors g hi 128).mpr (dvd_trans hg hmod)
  exact no64 g hi hg 64 ((divides_iff g 64).mp ((factors g hi 64).mp (proper _ hd hlt))) unit64

instance irrFact : Fact (Irreducible modulus) := ⟨irreducible⟩
noncomputable instance finiteField : Field R := AdjoinRoot.instField
noncomputable instance finiteType : Fintype R :=
  Fintype.ofEquiv _ (AdjoinRoot.powerBasisAux' monic).equivFun.toEquiv.symm

noncomputable def basis : Module.Basis (Fin 128) (ZMod 2) R :=
  (AdjoinRoot.powerBasisAux' monic).reindex (finCongr degree)

theorem basis_pow (i : Fin 128) : basis i=theta^i.val := by
  rw [basis,Module.Basis.reindex_apply]
  exact (AdjoinRoot.powerBasis' monic).basis_eq_pow ((finCongr degree).symm i)

noncomputable def bits : R ≃+ BitString 128 :=
  basis.equivFun.toAddEquiv.trans (AddEquiv.piCongrRight fun _ => BitString.bitEquiv.toAddEquiv)

theorem card : Fintype.card R=2^128 := by rw [Fintype.card_congr bits.toEquiv,BitString.card]

end Foundations.GaloisConcreteField
