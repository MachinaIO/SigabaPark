import Definitions.Def_Foundations_GaloisPrefixBound

/-! Section 9.7. In the ideal transcript the GHASH key is independent of
the adaptive choices. Bound pairwise overlap of the high 96 address bits,
which are invariant under increments of the low counter. -/
set_option maxRecDepth 4096
namespace Foundations.GaloisIVDomains
open Cslib SigabaNeo Probability.PMF GaloisPolynomial GaloisConcreteField GaloisLengths
open GaloisConcreteEncoding GaloisHashedIV GaloisPrefixBound GaloisBlockQueries

def emptyIV : NonceBytes := ⟨[],by decide⟩
theorem empty_hash (key : R) : hashed key emptyIV=0 := by
  have hz : lengthBlock (lengths (input emptyIV))=0 := by
    apply bits.injective
    rw [map_zero]
    change bits (bits.symm (lengthBits (lengths (input emptyIV)))) = 0
    rw [AddEquiv.apply_symm_apply]
    change lengthBits (0,0)=0
    funext i
    change Sum.elim (bigEndian 64 0) (bigEndian 64 0) (finSumFinEquiv.symm i)=false
    cases (finSumFinEquiv : Fin 64 ⊕ Fin 64 ≃ Fin 128).symm i with
    | inl j => change bigEndian 64 0 j=false; rw [bigEndian_bit]; simp
    | inr j => change bigEndian 64 0 j=false; rw [bigEndian_bit]; simp
  change GaloisDigest.ghash key (body block.toEmbedding (input emptyIV)) _=0
  rw [GaloisDigest.horner]
  have hb : body block.toEmbedding (input emptyIV)=[] :=
    List.length_eq_zero_iff.mp (body_len ..)
  simp [hb,hz]

def ivBlocks (x : NonceBytes) := (x.val.length+15)/16
noncomputable def fieldIV (key : R) (x : NonceBytes) := bits.symm (initial key x)

theorem single (x : NonceBytes) (hne : x.val≠[]) (a : R) :
    prob (uniformOfFintype R) (fun k => hashed k x=a) ≤ ((ivBlocks x+1:ℕ):ℝ)/2^128 := by
  have ne : x≠emptyIV := fun h => hne (congrArg Subtype.val h)
  have h := difference x emptyIV ne a
  simp only [empty_hash,sub_zero] at h
  change _ ≤ ((max (ivBlocks x) 0+1:ℕ):ℝ)/2^128 at h
  simpa only [Nat.max_zero] using h

theorem mixed (x y : NonceBytes) (hx : x.val.length≠12) (ne : x.val≠[])
    (hy : y.val.length=12) (a : R) :
    prob (uniformOfFintype R) (fun k => fieldIV k x-fieldIV k y=a) ≤ ((ivBlocks x+1:ℕ):ℝ)/2^128 := by
  simpa only [fieldIV,initial,hx,hy,ite_false,ite_true,AddEquiv.symm_apply_apply,sub_eq_iff_eq_add] using
    single x ne (a+bits.symm (wire (GaloisCounter.mask (short y.val))))

theorem shared (x y : NonceBytes) (hx : x.val.length≠12) (ne : x.val≠[]) (hne : x≠y) :
    prob (uniformOfFintype R) (fun k =>
      tagPrefix 96 32 rfl (fieldIV k x)=tagPrefix 96 32 rfl (fieldIV k y)) ≤
      ((max (ivBlocks x) (ivBlocks y)+1:ℕ):ℝ)/2^96 := by
  have eq : (fun k => tagPrefix 96 32 rfl (fieldIV k x)=tagPrefix 96 32 rfl (fieldIV k y)) =
      (fun k => tagPrefix 96 32 rfl (fieldIV k x-fieldIV k y)=0) := by
    funext k
    apply propext
    constructor
    · intro h
      funext i
      have e := congrFun h i
      simp only [first_bit] at e
      rw [first_bit,map_sub,Pi.sub_apply,e,sub_self]
      rfl
    · intro h
      funext i
      have e := congrFun h i
      simp only [first_bit,map_sub,Pi.sub_apply,Pi.zero_apply,sub_eq_zero] at e
      simpa only [first_bit] using e
  rw [eq]
  apply project
  intro a
  by_cases hy : y.val.length=12
  · apply (mixed x y hx ne hy a).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.add_le_add_right (Nat.le_max_left _ _) 1
  · simpa only [fieldIV,initial,hx,hy,ite_false,AddEquiv.symm_apply_apply,ivBlocks] using difference x y hne a

/-- The transcript may contain the choices of a stateful strategy, including
a terminal nonce. Each index selects a candidate pair after that transcript. -/
theorem adaptive {S : Type} (law : PMF S) (n B : ℕ) (left right : S → Fin n → NonceBytes)
    (valid : ∀ s i, (left s i).val.length≠12 ∧ (left s i).val≠[] ∧ left s i≠right s i ∧
      max (ivBlocks (left s i)) (ivBlocks (right s i))≤B) :
    prob (law.bind fun s => (uniformOfFintype R).map fun k =>
      decide (∃ i, tagPrefix 96 32 rfl (fieldIV k (left s i)) =
        tagPrefix 96 32 rfl (fieldIV k (right s i)))) (·=true) ≤
      (n:ℝ)*(((B+1:ℕ):ℝ)/2^96) := by
  apply GaloisMaskGame.bind_bound _ _ _ _ (by positivity)
  intro s
  unfold prob
  rw [PMF.toOuterMeasure_map_apply]
  change prob (uniformOfFintype R) (fun k => decide _ = true) ≤ _
  simp only [decide_eq_true_eq]
  conv_rhs => rw [← Fintype.card_fin n]
  apply union_bound _ _ _ (fun _ h => h) _ (by positivity)
  intro i
  obtain ⟨hx,ne,hn,hb⟩ := valid s i
  apply (shared _ _ hx ne hn).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.add_le_add_right hb 1

end Foundations.GaloisIVDomains
