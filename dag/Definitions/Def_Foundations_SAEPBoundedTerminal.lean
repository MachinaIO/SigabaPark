import Definitions.Def_Foundations_SAEPDriverTransfer

/-! The terminal RSA decoder only reads predictor answers produced within
the predictor clock. Its correctness on these bounded frames suffices for
the full RSA instance-law transfer. -/
namespace Foundations.SAEPBoundedTerminal
open SigabaNeo Cslib ROM RSA SAEPInstanceTransfer SAEPInstancePredictor
open SAEPBlindedPredictions SAEPUnitDriverLaw SAEPDriverTransfer
open scoped ENNReal

def DecodesWithin (rp : RSA.Params) (bits cap : ℕ) (E : Machine) := ∀ pq∈primePairs rp.primeBits rp.e,
  let n := pq.1*pq.2
  ∀ y : ℕ,y<n → ∀ u v : (ZMod n)ˣ,∀ r s : Word,r.length≤cap → s.length≤cap →
    E.run (encodeTuple [s,r,ctx (W rp) rp.e.size n y (u : ZMod n).val (v : ZMod n).val rp.e]) =
      PMF.pure (decoded (W rp) n (n.size-1-bits) u v (SAEPPlusRSA.number r) (SAEPPlusRSA.number s))

theorem instance_law (rp : RSA.Params) (bits p q : ℕ) (P E : Machine) (key : (p,q)∈primePairs rp.primeBits rp.e)
    (decode : DecodesWithin rp bits P.time E) (y : ℕ) (hy : y<p*q) :
    run rp bits (predictor rp P) (p*q) y=((ideal rp P (p*q) y).bind E.run) := by
  let n := p*q
  obtain ⟨hp,hq,_,_,_⟩ := RSATDF.MachAssembly.primePairs_facts key
  have hn : 1<n := by dsimp [n];nlinarith [hp.two_le,hq.two_le]
  letI : NeZero n := ⟨by omega⟩
  change run rp bits (predictor rp P) n y=_
  rw [run,dif_neg (by omega : n≠0),ideal,RSAHashBridge.unitLaw n hn]
  simp only [SAEPBlindAverage.experiment,SAEPBlindUnits.units,PMF.bind_map,PMF.bind_bind,
    PMF.map_bind,Function.comp_def]
  apply Probability.PMF.bind_congr_on_support;intro u _
  apply Probability.PMF.bind_congr_on_support;intro v _
  rw [←SAEPDyadicBlinders.round_unit]
  have eqnat (c : (ZMod n)ˣ) :
      ((c : ZMod n)^rp.e*(y : ZMod n)).val=y*(c : ZMod n).val^rp.e%n := by
    rw [←ZMod.val_natCast];congr 1;simp [mul_comm]
  have other : (((v : ZMod n)*(↑(u⁻¹) : ZMod n))^rp.e*
      ((u : ZMod n)^rp.e*(y : ZMod n)))=(v : ZMod n)^rp.e*y := SAEPBlindedImages.ratio_image u v rp.e y
  simp only [SAEPDyadicBlinders.round,RSAHashBridge.encodeUnit,ZMod.natCast_zmod_val,ZMod.inv_coe_unit,
    predictor,branch,PMF.bind_map,PMF.map_comp,PMF.bind_bind,Function.comp_def,other,eqnat]
  apply Probability.PMF.bind_congr_on_support;intro r hr
  rw [PMF.map]
  apply Probability.PMF.bind_congr_on_support;intro s hs
  exact (decode (p,q) key y hy u v r s (ElGamalM.length_le_time_of_mem P _ _ hr)
    (ElGamalM.length_le_time_of_mem P _ _ hs)).symm

theorem transfer (rp : RSA.Params) (keys : (primePairs rp.primeBits rp.e).Nonempty)
    (b L : ℕ) (hl : 0<L) (large : 4*L≤b)
    (margin : ∀ pq∈primePairs rp.primeBits rp.e,(2*L+1)*b≤L*(pq.1*pq.2).size)
    (P E : Machine) (decode : DecodesWithin rp b P.time E) :
    (∑' pq,modLaw rp keys pq * prediction rp b (predictor rp P) (pq.1*pq.2)^2) ≤
      1024*mass (SAEPDriverTransfer.machine rp P E) (rsaInstances rp)+128/(2:ℝ≥0∞)^(b/L) := by
  apply (dominated_transfer rp keys b L hl large margin (predictor rp P) (SAEPDriverTransfer.machine rp P E) 256 ?_).trans_eq
  · ring
  · intro pq hk y hy out
    rw [instance_law rp b pq.1 pq.2 P E hk decode y hy,SAEPDriverTransfer.machine,Machine.run_andThenLin,PMF.bind_apply,PMF.bind_apply,
      ←ENNReal.tsum_mul_left]
    apply tsum_le_tsum;intro z
    exact (mul_le_mul_left (compare rp P pq.1 pq.2 y hk hy z) _).trans_eq (mul_assoc ..)

end Foundations.SAEPBoundedTerminal
