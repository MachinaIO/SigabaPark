import Definitions.Def_Foundations_SAEPInstancePredictor
/-! Compare ideal unit blinding with both random words drawn by the
actual predictor machine on generated RSA moduli. The bound is pointwise
on the entire output, so it persists through subsequent tape programs. -/
namespace Foundations.SAEPUnitDriverLaw
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM RSA SAEPInstancePredictor
open SAEPBlindedPredictions
open scoped ENNReal

noncomputable def draw (rp : RSA.Params) := uniformBelow (2^W rp)
noncomputable def branch (rp : RSA.Params) (P : Machine) (n y u v : ℕ) :=
  let w := W rp
  (P.run (input w n (y*u^rp.e%n))).bind fun r =>
    (P.run (input w n (y*v^rp.e%n))).map fun s => encodeTuple [s,r,ctx w rp.e.size n y u v rp.e]
noncomputable def ideal (rp : RSA.Params) (P : Machine) (n y : ℕ) :=
  (RSAHashBridge.uniformUnit n).bind fun u => (RSAHashBridge.uniformUnit n).bind (branch rp P n y u)

theorem front (rp : RSA.Params) (P : Machine) (n y : ℕ) :
    (SAEPInstancePredictor.driver rp P).run (rsaWord rp n y) =
      (draw rp).bind fun u => (draw rp).bind fun v => (rest rp P).run
        (encodeTuple (encodeTuple [toBits (W rp) u,toBits (W rp) v]::source rp n y)) := by
  rw [SAEPInstancePredictor.driver,Machine.run_andThenLin,front_law,SealedTagFreshMachine.distribution,
    draw,←RSATDF.MachineLemmas.uniformBelow_two_pow]
  simp only [PMF.bind_map,PMF.bind_bind,Function.comp_def]
  apply Probability.PMF.bind_congr_on_support;intro u hu
  apply Probability.PMF.bind_congr_on_support;intro v hv
  have ul := BitString.length_of_mem_support_uniformList hu
  have vl := BitString.length_of_mem_support_uniformList hv
  rw [show toBits (W rp) (val u)=u from ul ▸ toBits_val u,
    show toBits (W rp) (val v)=v from vl ▸ toBits_val v]

theorem one (rp : RSA.Params) (p q x : ℕ) (key : (p,q)∈primePairs rp.primeBits rp.e) :
    RSAHashBridge.uniformUnit (p*q) x≤16*draw rp x := by
  obtain ⟨hp,hq,hd,_,hn⟩ := RSATDF.MachAssembly.primePairs_facts key
  have gt : 1<p*q := by nlinarith [hp.two_le,hq.two_le]
  by_cases hx : x<p*q
  · apply (RSAHashBridge.pointwise hp hq hd x).trans
    have ⟨pp,qq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp key).1
    have pl := (Finset.mem_Ico.mp (Finset.mem_filter.mp pp).1).1
    have ql := (Finset.mem_Ico.mp (Finset.mem_filter.mp qq).1).1
    have len : 0<rp.primeBits := by
      by_contra! small
      have he := (Finset.mem_Ico.mp (Finset.mem_filter.mp pp).1).2
      have := hp.two_le;rw [Nat.eq_zero_of_le_zero small,pow_zero] at he;omega
    have size : 2^(W rp)≤4*(p*q) := by
      rw [show W rp=(rp.primeBits-1)+(rp.primeBits-1)+2 by dsimp [W];omega,pow_add,pow_add]
      nlinarith [Nat.mul_le_mul pl ql]
    have hcap : x<2^W rp := hx.trans hn
    rw [draw,RSATDF.uniformBelow_apply_of_lt hx,RSATDF.uniformBelow_apply_of_lt hcap]
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
    rw [←div_eq_mul_inv,←div_eq_mul_inv]
    apply (div_le_div_iff₀ (by exact_mod_cast (show 0<p*q by omega))
      (by exact_mod_cast (show 0<2^W rp by positivity))).mpr
    have h : ((2^W rp:ℕ):ℝ)≤4*(p*q:ℕ) := by exact_mod_cast size
    linarith
  · simp [RSAHashBridge.uniformUnit,gt,Probability.PMF.uniformOfFinset_apply,RSAHashBridge.units,hx]

theorem compare (rp : RSA.Params) (P : Machine) (p q y : ℕ) (key : (p,q)∈primePairs rp.primeBits rp.e)
    (hy : y<p*q) (out : Word) :
    ideal rp P (p*q) y out≤256*(SAEPInstancePredictor.driver rp P).run (rsaWord rp (p*q) y) out := by
  obtain ⟨hp,hq,_,_,hn⟩ := RSATDF.MachAssembly.primePairs_facts key
  have gt : 1<p*q := by nlinarith [hp.two_le,hq.two_le]
  rw [front,ideal]
  simp only [PMF.bind_apply,←ENNReal.tsum_mul_left]
  apply tsum_le_tsum;intro u;apply tsum_le_tsum;intro v
  dsimp only
  by_cases hu : u<p*q
  · by_cases hv : v<p*q
    · rw [rest_law rp P (p*q) y u v hn hy hu hv]
      calc _ ≤ (16*draw rp u)*((16*draw rp v)*branch rp P (p*q) y u v out) :=
                mul_le_mul' (one rp p q u key) (mul_le_mul_left (one rp p q v key) _)
           _ = _ := by unfold branch;ring
    · simp [RSAHashBridge.uniformUnit,gt,Probability.PMF.uniformOfFinset_apply,RSAHashBridge.units,hv]
  · simp [RSAHashBridge.uniformUnit,gt,Probability.PMF.uniformOfFinset_apply,RSAHashBridge.units,hu]
end Foundations.SAEPUnitDriverLaw
