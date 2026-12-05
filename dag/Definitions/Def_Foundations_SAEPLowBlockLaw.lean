import Definitions.Def_Foundations_SAEPInstanceTransfer
import Definitions.Def_Foundations_RSAUnitAverage

/-! # Low-block prediction on uniform padded words and RSA units
A uniform big-endian word of width one below the modulus width has density
at most two relative to a uniform residue. Splitting off the nonunits gives
an additive loss determined by the two RSA primes. -/
namespace Foundations.SAEPLowBlockLaw
open SigabaNeo Cslib RSA RSAHashBridge RSATDF SAEPPlusRSA
open scoped ENNReal

theorem number_uniform (W : ℕ) :
    (uniformWord W).map number = uniformBelow (2^W) := by
  let e : (Fin W → Bool) ≃ Fin (2^W) := Equiv.ofBijective
    (fun f => ⟨number (List.ofFn f),by simpa [number] using Lattices.Algo.val_lt (List.ofFn f).reverse⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro f g h
      apply List.ofFn_injective
      apply List.reverse_injective
      exact Lattices.Algo.eq_of_val_eq (by simp) (congrArg Fin.val h),by simp⟩)
  rw [← MachineLemmas.uniformBelow_two_pow,MachineLemmas.map_val_uniformList']
  change (BitString.uniformList W).map number = _
  rw [BitString.uniformList,PMF.map_comp,←Probability.PMF.uniformOfFintype_map_equiv e,PMF.map_comp]
  rfl

theorem density {n : ℕ} (hn : 0<n) (x : ℕ) :
    uniformBelow (2^(n.size-1)) x ≤ 2*uniformBelow n x := by
  let D := 2^(n.size-1)
  have hs := Nat.size_pos.mpr hn
  have lower : D≤n := Nat.lt_size.mp (by omega)
  have upper : n≤2*D := by
    have h := Nat.lt_size_self n
    rw [show n.size=n.size-1+1 by omega,pow_succ,mul_comm] at h
    exact h.le
  by_cases hx : x<D
  · rw [uniformBelow_apply_of_lt hx,uniformBelow_apply_of_lt (hx.trans_le lower)]
    have hd : 0<D := by dsimp [D]; positivity
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp only [ENNReal.toReal_inv,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
    rw [←one_div,←div_eq_mul_inv]
    exact (div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast hn)).mpr (by simpa using (show (n:ℝ)≤2*(D:ℝ) by exact_mod_cast upper))
  · rw [uniformBelow_eq Nat.one_le_two_pow,Probability.PMF.uniformOfFinset_apply,if_neg (by simpa [D] using hx)]
    exact bot_le

theorem nonunits_card {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) :
    ((Finset.range (p*q)) \ units (p*q)).card=p+q-1 := by
  rw [Finset.card_sdiff_of_subset (show units (p*q)⊆Finset.range (p*q) from Finset.filter_subset ..),Finset.card_range]
  change p*q-(p*q).totient=_
  rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hne),Nat.totient_prime hp,Nat.totient_prime hq]
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
  subst p; subst q
  simp [Nat.succ_mul,Nat.mul_succ]
  omega

theorem low_block {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q)
    [NeZero (p*q)] (P : ZMod (p*q) → PMF ℕ) (e k : ℕ) :
    (∑' w,uniformWord ((p*q).size-1) w *
      P ((number w : ZMod (p*q))^e) (number w%2^k)) ≤
      2*(SAEPBlindAverage.score (SAEPBlindUnits.units (p*q)) P 1 e k +
        (p+q-1:ℕ)/((p*q:ℕ):ℝ≥0∞)) := by
  classical
  let n := p*q
  have hn : 1<n := by dsimp [n]; nlinarith [hp.two_le,hq.two_le]
  let F := fun x : ℕ => P ((x:ZMod n)^e) (x%2^k)
  let S := Finset.range n \ units n
  have bound (x : ℕ) : uniformBelow n x*F x ≤ uniformUnit n x*F x+
      (if x∈S then (n:ℝ≥0∞)⁻¹ else 0) := by
    by_cases hx : x<n
    · by_cases hc : x.Coprime n
      · exact (mul_le_mul_left (RSAUnitAverage.unit_dom hn hx hc) _).trans (le_add_right le_rfl)
      · have hs : x∈S := by simp [S,units,hx,Nat.coprime_comm,hc]
        rw [if_pos hs,uniformBelow_apply_of_lt hx]
        exact (mul_le_of_le_one_right (by positivity) (PMF.coe_le_one _ _)).trans (le_add_left le_rfl)
    · rw [uniformBelow_eq hn.le,Probability.PMF.uniformOfFinset_apply,if_neg (by simpa using hx),zero_mul]
      exact bot_le
  have unitMean : (∑' x,uniformUnit n x*F x)=
      SAEPBlindAverage.score (SAEPBlindUnits.units n) P 1 e k := by
    rw [unitLaw n hn,Probability.PMF.tsum_map_mul]
    simp [F,encodeUnit,SAEPBlindAverage.score,SAEPBlindUnits.units]
  have err : (∑' x,if x∈S then (n:ℝ≥0∞)⁻¹ else 0)= (p+q-1:ℕ)/(n:ℝ≥0∞) := by
    rw [tsum_eq_sum (s:=S) (fun x hx => if_neg hx)]
    simp only [Finset.sum_ite_mem,Finset.inter_self,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
    rw [show S.card=p+q-1 from nonunits_card hp hq hne]
  change (∑' w,uniformWord (n.size-1) w*F (number w))≤_
  rw [←Probability.PMF.tsum_map_mul,number_uniform]
  calc _ ≤ ∑' x,2*(uniformBelow n x*F x) := tsum_le_tsum fun x =>
          (mul_le_mul_left (density (by omega : 0<n) x) _).trans_eq (mul_assoc ..)
       _ ≤ 2*(∑' x,(uniformUnit n x*F x + (if x∈S then (n:ℝ≥0∞)⁻¹ else 0))) := by
          rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right (tsum_le_tsum bound) _
       _ = _ := by rw [ENNReal.tsum_add,unitMean,err]
/-- The same error bound works for every modulus at the given prime width. -/
theorem nonunit_loss {p q l e : ℕ} (hk : (p,q)∈primePairs l e) :
    ((p+q-1:ℕ):ℝ≥0∞)/((p*q:ℕ):ℝ≥0∞) ≤ 2/((2:ℝ≥0∞)^(l-1)) := by
  obtain ⟨hp,hq,_,_,_⟩ := MachAssembly.primePairs_facts hk
  simp only [primePairs,Finset.mem_filter,Finset.mem_product] at hk
  obtain ⟨⟨pk,qk⟩,_⟩ := hk
  have a := (mem_goodPrimes pk).1
  have b := (mem_goodPrimes qk).1
  change 2^(l-1)≤p at a
  change 2^(l-1)≤q at b
  have natBound : (p+q-1)*2^(l-1)≤2*(p*q) := calc
    _ ≤ (p+q)*2^(l-1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ p*q+q*p := by rw [Nat.add_mul]; exact Nat.add_le_add (Nat.mul_le_mul_left _ b) (Nat.mul_le_mul_left _ a)
    _ = _ := by ring
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp only [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,ENNReal.toReal_pow]
  exact (div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos hp.pos hq.pos) (by positivity)).mpr
    (by exact_mod_cast natBound)

/-- Average low-block prediction in the actual RSA key law, with the
modulus-dependent seed width and the public predictor inside the average. -/
theorem generated (rp : RSA.Params) (keys : (primePairs rp.primeBits rp.e).Nonempty)
    (b : ℕ) (P : SAEPInstanceTransfer.Predictor) :
    let D := modLaw rp keys
    let chance := fun n : ℕ => ∑' w,uniformWord (n.size-1) w *
      P n ((number w : ZMod n)^rp.e) (number w%2^(n.size-1-b))
    (∑' pq,D pq * chance (pq.1*pq.2)) ≤ 2*((∑' pq,D pq *
      SAEPInstanceTransfer.prediction rp b P (pq.1*pq.2))+2/(2:ℝ≥0∞)^(rp.primeBits-1)) := by
  intro D chance
  let loss := 2/(2:ℝ≥0∞)^(rp.primeBits-1)
  let score := fun pq : ℕ×ℕ => SAEPInstanceTransfer.prediction rp b P (pq.1*pq.2)
  calc _ ≤ ∑' pq, D pq*(2*(score pq+loss)) := by
          apply tsum_le_tsum
          intro pq
          by_cases hit : pq∈D.support
          · have hk : pq∈primePairs rp.primeBits rp.e := by
              simpa [D,modLaw,Probability.PMF.mem_support_uniformOfFinset_iff] using hit
            obtain ⟨hp,hq,hne,hn,_⟩ := MachAssembly.primePairs_facts hk
            have nz : pq.1*pq.2≠0 := by omega
            haveI : NeZero (pq.1*pq.2) := ⟨nz⟩
            apply mul_le_mul_right
            apply (low_block hp hq hne (P _) _ _).trans
            simp only [score,SAEPInstanceTransfer.prediction,dif_neg nz]
            exact mul_le_mul_right (add_le_add_right (nonunit_loss hk) _) _
          · simp [(PMF.apply_eq_zero_iff ..).mpr hit]
       _ = _ := by
          simp only [mul_left_comm (D _) 2,mul_add,ENNReal.tsum_mul_left,ENNReal.tsum_add,
            ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul,score,loss]
end Foundations.SAEPLowBlockLaw
