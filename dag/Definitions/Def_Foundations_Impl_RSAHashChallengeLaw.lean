import Definitions.Def_Foundations_Impl_RSAHashPublicSampler
import CslibFrontier.Probability.PMF.Uniform

namespace Foundations.RSAHashBridge
open Cslib RSA

def encodeUnit (n : ℕ) (u : (ZMod n)ˣ) := (u:ZMod n).val

noncomputable def unitEquiv (n : ℕ) [NeZero n] : (ZMod n)ˣ ≃ units n where
  toFun u := ⟨encodeUnit n u,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
    (ZMod.val_coe_unit_coprime u).symm⟩⟩
  invFun x := ZMod.unitOfCoprime x.1 (Finset.mem_filter.mp x.2).2.symm
  left_inv u := Units.ext (ZMod.natCast_zmod_val _)
  right_inv x := Subtype.ext (ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp x.2).1))

theorem unitLaw (n : ℕ) [NeZero n] (hn : 1<n) :
    uniformUnit n = (Probability.PMF.uniformOfFintype (ZMod n)ˣ).map (encodeUnit n) := by
  haveI : Nonempty (units n) := Finset.nonempty_coe_sort.mpr (units_nonempty hn)
  change uniformUnit n = (Probability.PMF.uniformOfFintype (ZMod n)ˣ).map (Subtype.val ∘ unitEquiv n)
  rw [← PMF.map_comp,Probability.PMF.uniformOfFintype_map_equiv,Probability.PMF.uniformOfFintype_finset_map_val,
    uniformUnit,dif_pos hn]

theorem challenge_eq (n e : ℕ) [NeZero n] (hn : 1<n) (hc : (Nat.card (ZMod n)ˣ).Coprime e) :
    (uniformUnit n).map (fun x => x^e%n) = uniformUnit n := by
  let perm := powCoprime hc
  have hpow (u : (ZMod n)ˣ) : encodeUnit n u ^ e % n = encodeUnit n (perm u) := by
    change (u:ZMod n).val ^ e % n = ((u:ZMod n)^e).val
    rw [← ZMod.val_natCast,Nat.cast_pow,ZMod.natCast_zmod_val]
  rw [unitLaw n hn,PMF.map_comp]
  change (Probability.PMF.uniformOfFintype (ZMod n)ˣ).map (fun u => encodeUnit n u ^ e % n) = _
  simp_rw [hpow]
  change (Probability.PMF.uniformOfFintype (ZMod n)ˣ).map (encodeUnit n ∘ perm) = _
  rw [← PMF.map_comp,Probability.PMF.uniformOfFintype_map_equiv]

theorem public_from_preimages (rp : RSA.Params) (h : (primePairs rp.primeBits rp.e).Nonempty) :
    ((modLaw rp h).bind fun pq => (uniformUnit (pq.1*pq.2)).map
      (fun x => (pq.1*pq.2,x^rp.e%(pq.1*pq.2)))) = publicIdeal rp h := by
  apply RSATDF.MachAssembly.bind_congr_support
  intro pq hpq
  rw [modLaw,Probability.PMF.mem_support_uniformOfFinset_iff] at hpq
  obtain ⟨hp,hq,hd,-⟩ := RSATDF.MachAssembly.primePairs_facts hpq
  have hn : 1<pq.1*pq.2 := by nlinarith [hp.two_le,hq.two_le]
  haveI : NeZero (pq.1*pq.2) := ⟨by omega⟩
  simp only [primePairs,Finset.mem_filter,Finset.mem_product] at hpq
  have hc := ((Finset.mem_filter.mp hpq.1.1).2.2.mul_right (Finset.mem_filter.mp hpq.1.2).2.2).symm
  have eqn := challenge_eq (pq.1*pq.2) rp.e hn (by
    rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hd),
      Nat.totient_prime hp,Nat.totient_prime hq]; exact hc)
  simpa only [PMF.map_comp,Function.comp_def,RSATDF.modOf] using congrArg (fun μ : PMF ℕ => μ.map (Prod.mk (pq.1*pq.2))) eqn

end Foundations.RSAHashBridge
