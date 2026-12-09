import Definitions.Def_Foundations_IBEHashedIdentity
/-! # Concrete one-key bit-guess game for the hashed-identity transform
After ten public queries the client selects one colliding pair if available.
It decrypts the challenge using a key for the other external name and
otherwise guesses a fair independent bit. The success calculation is over
the exact uniform finite table space. -/
namespace Foundations.IBEOneKeyGame
open SigabaNeo IBEIdentityCollisions IBEHashedIdentity
variable (p : IBE.Params) (impl : Impl IBE.sig) (encode : Fin 256 → W) (keys : W × W)
noncomputable def success (h : Table 10 256) (m₀ m₁ : W) : ℝ :=
  match select h with
  | none => 1/2
  | some (i,j) =>
    let decrypted m := decryptLaw p impl encode h keys i j m
    (((decrypted m₀ m₀).toReal) + (1-(decrypted m₁ m₀).toReal))/2
theorem single (hc : IBE.Correct p impl) (valid : ∀ d, IBE.IsId p (encode d))
    (hk : keys ∈ (IBE.setup p impl).support) (h : Table 10 256) (m₀ m₁ : W)
    (hm₀ : IBE.IsMsg p m₀) (hm₁ : IBE.IsMsg p m₁) (ne : m₀≠m₁) :
    success p impl encode keys h m₀ m₁ = if Function.Injective h then 1/2 else 1 := by
  cases hs : select h with
  | none =>
    have inj : Function.Injective h := by
      by_contra hn
      simpa [hs] using (found h).mpr hn
    simp [success,hs,inj]
  | some u =>
    obtain ⟨i,j⟩ := u
    have hn := (found h).mp (by simp [hs])
    have h₀ := (selected p impl hc encode valid h i j hs keys hk m₀ hm₀).2
    have h₁ := (selected p impl hc encode valid h i j hs keys hk m₁ hm₁).2
    have hz := (PMF.apply_eq_one_iff _ _).mp h₁
    have bad : decryptLaw p impl encode h keys i j m₁ m₀=0 := by
      apply (PMF.apply_eq_zero_iff _ _).mpr
      rw [hz]
      exact ne
    simp [success,hs,hn,h₀,bad]
    <;> norm_num
noncomputable def average (m₀ m₁ : W) : ℝ :=
  (∑ h : Table 10 256, success p impl encode keys h m₀ m₁)/(256:ℝ)^10
theorem advantage (hc : IBE.Correct p impl) (valid : ∀ d, IBE.IsId p (encode d))
    (hk : keys ∈ (IBE.setup p impl).support) (m₀ m₁ : W)
    (hm₀ : IBE.IsMsg p m₀) (hm₁ : IBE.IsMsg p m₁) (ne : m₀≠m₁) :
    11/256 < average p impl encode keys m₀ m₁-1/2 := by
  classical
  have step (h : Table 10 256) : success p impl encode keys h m₀ m₁ =
      1/2 + (if ¬Function.Injective h then (1:ℝ) else 0)/2 := by
    rw [single p impl encode keys hc valid hk h m₀ m₁ hm₀ hm₁ ne]
    by_cases hi : Function.Injective h <;> norm_num [hi]
  unfold average
  simp_rw [step]
  rw [Finset.sum_add_distrib]
  simp only [←Finset.sum_div]
  have num : (∑ h : Table 10 256, if ¬Function.Injective h then (1:ℝ) else 0) = count 10 256 := by
    rw [Finset.sum_boole,count,Fintype.card_subtype]
  rw [num,count_eq]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
  norm_num [Nat.descFactorial_succ,Nat.descFactorial_zero]
end Foundations.IBEOneKeyGame
