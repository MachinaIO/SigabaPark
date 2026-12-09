import Definitions.Def_Foundations_SAEPBlindUnits
import Definitions.Def_Foundations_SAEPMargin
import Definitions.Def_Foundations_Impl_RSAHashChallengeLaw

/-! # Blinded recovery at the actual RSA generator widths
Once the formatted high block reaches four times the fractional margin
parameter, both primes bound the Euclidean search interval and are odd.
The exceptional unit fraction is at most 128 divided by the margin power. -/
namespace Foundations.SAEPGeneratedRecovery
open Cslib RSA SAEPTwoBlocks SAEPBlindAverage
open scoped ENNReal

theorem width_bounds (rp : Params) (p q b L : ℕ) (key : (p,q)∈primePairs rp.primeBits rp.e)
    (hl : 0<L) (large : 4*L≤b) (margin : (2*L+1)*b≤L*(p*q).size) :
    b+1≤(p*q).size ∧ bound (p*q) ((p*q).size-1-b)≤p ∧
    bound (p*q) ((p*q).size-1-b)≤q ∧ 2<p ∧ 2<q := by
  obtain ⟨hp,hq,_,_,cap⟩ := RSATDF.MachAssembly.primePairs_facts key
  change p*q<2^(2*rp.primeBits) at cap
  have upper := Nat.size_le.mpr cap
  have twice : L*(2*(b+2)) ≤ L*(2*rp.primeBits) := by
    calc _ ≤ (2*L+1)*b := by nlinarith
         _ ≤ _ := margin.trans (Nat.mul_le_mul_left L upper)
  have small := Nat.le_of_mul_le_mul_left twice hl
  have fits : b+1≤(p*q).size := by
    by_contra! h
    have := Nat.mul_le_mul_left L (show (p*q).size≤b by omega)
    nlinarith
  obtain ⟨⟨hpk,hqk⟩,_⟩ := Finset.mem_filter.mp key
    |>.imp (fun h => Finset.mem_product.mp h) id
  have loP := (RSATDF.mem_goodPrimes hpk).1
  have loQ := (RSATDF.mem_goodPrimes hqk).1
  have exp : 2^(b+1)≤2^(rp.primeBits-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have four : 2^2≤2^(b+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have bound' := (SAEPMargin.interval _ _ fits).trans exp
  exact ⟨fits,bound'.trans loP,bound'.trans loQ,(by change 2<p;omega),(by change 2<q;omega)⟩

theorem recovery (rp : Params) (p q b L : ℕ) [NeZero (p*q)]
    (key : (p,q)∈primePairs rp.primeBits rp.e) (hl : 0<L)
    (large : 4*L≤b) (margin : (2*L+1)*b≤L*(p*q).size)
    (x : (ZMod (p*q))ˣ) (P : ZMod (p*q) → PMF ℕ) :
    let k := (p*q).size-1-b
    score (SAEPBlindUnits.units (p*q)) P 1 rp.e k ^ 2 ≤
      experiment (SAEPBlindUnits.units (p*q)) P ((x : ZMod (p*q))^rp.e) rp.e k (some (x : ZMod (p*q))) +
      128/(2:ℝ≥0∞)^(b/L) := by
  obtain ⟨hp,hq,hd,hn,_⟩ := RSATDF.MachAssembly.primePairs_facts key
  obtain ⟨fits,bp,bq,op,oq⟩ := width_bounds rp p q b L key hl large margin
  have cp : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have cq : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr (by omega)
  have cu : IsUnit (2 : ZMod (p*q)) := by
    exact (ZMod.isUnit_iff_coprime 2 (p*q)).mpr (Nat.coprime_mul_iff_left.mpr ⟨cp,cq⟩).symm
  apply (SAEPBlindUnits.recovery hp hq rp.e _ bp bq (cu.pow _) x P).trans
  apply add_le_add le_rfl
  have card : p*q≤4*Fintype.card (ZMod (p*q))ˣ := by
    rw [ZMod.card_units_eq_totient]
    exact RSAHashBridge.quarter hp hq hd
  have count := SAEPMargin.count (p*q) b L hn hl fits margin
  have natBound := count.trans (Nat.mul_le_mul_left 32 card)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp only [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,ENNReal.toReal_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  norm_cast
  omega
end Foundations.SAEPGeneratedRecovery
