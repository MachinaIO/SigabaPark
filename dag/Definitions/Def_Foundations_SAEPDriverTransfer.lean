import Definitions.Def_Foundations_SAEPUnitDriverLaw
/-! RSA instance transfer with the actual sampling and prediction driver.
The remaining decoder contract is deterministic and only concerns
canonical unit blinders and two recorded predictor answers. -/
namespace Foundations.SAEPDriverTransfer
open SigabaNeo Cslib ROM RSA SAEPInstanceTransfer SAEPInstancePredictor
open SAEPBlindedPredictions SAEPUnitDriverLaw
open scoped ENNReal

noncomputable def predictor (rp : RSA.Params) (P : Machine) : Predictor := fun n z =>
  (P.run (input (W rp) n z.val)).map SAEPPlusRSA.number

noncomputable def decoded (w n k : ℕ) (u v : (ZMod n)ˣ) (r s : ℕ) : Word :=
  let a := (v/u : (ZMod n)ˣ)
  let d := ((a : ZMod n)*r-s)*((2:ZMod n)^k)⁻¹
  let res := SAEPUnsignedDecoder.decoder n (a : ZMod n).val d.val (SAEPTwoBlocks.bound n k)
  output w (res.map fun j => (↑(u⁻¹) : ZMod n)*((r+2^k*j:ℕ):ZMod n))

noncomputable def machine (rp : RSA.Params) (P E : Machine) :=
  (SAEPInstancePredictor.driver rp P).andThenLin E

def Decodes (rp : RSA.Params) (bits : ℕ) (E : Machine) := ∀ pq∈primePairs rp.primeBits rp.e,
  let n := pq.1*pq.2
  ∀ y : ℕ,y<n → ∀ u v : (ZMod n)ˣ,∀ r s : Word,
    E.run (encodeTuple [s,r,ctx (W rp) rp.e.size n y (u : ZMod n).val (v : ZMod n).val rp.e]) =
      PMF.pure (decoded (W rp) n (n.size-1-bits) u v (SAEPPlusRSA.number r) (SAEPPlusRSA.number s))

theorem instance_law (rp : RSA.Params) (bits p q : ℕ) (P E : Machine) (key : (p,q)∈primePairs rp.primeBits rp.e)
    (decode : Decodes rp bits E) (y : ℕ) (hy : y<p*q) :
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
  apply Probability.PMF.bind_congr_on_support;intro r _
  rw [PMF.map]
  apply Probability.PMF.bind_congr_on_support;intro s _
  exact (decode (p,q) key y hy u v r s).symm

theorem transfer (rp : RSA.Params) (keys : (primePairs rp.primeBits rp.e).Nonempty)
    (b L : ℕ) (hl : 0<L) (large : 4*L≤b)
    (margin : ∀ pq∈primePairs rp.primeBits rp.e,(2*L+1)*b≤L*(pq.1*pq.2).size)
    (P E : Machine) (decode : Decodes rp b E) :
    (∑' pq,modLaw rp keys pq * prediction rp b (predictor rp P) (pq.1*pq.2)^2) ≤
      1024*mass (machine rp P E) (rsaInstances rp)+128/(2:ℝ≥0∞)^(b/L) := by
  apply (dominated_transfer rp keys b L hl large margin (predictor rp P) (machine rp P E) 256 ?_).trans_eq
  · ring
  · intro pq hk y hy out
    rw [instance_law rp b pq.1 pq.2 P E hk decode y hy,machine,Machine.run_andThenLin,PMF.bind_apply,PMF.bind_apply,
      ←ENNReal.tsum_mul_left]
    apply tsum_le_tsum;intro z
    exact (mul_le_mul_left (compare rp P pq.1 pq.2 y hk hy z) _).trans_eq (mul_assoc ..)

theorem uniform : ∃ K d : ℕ,∀ rp : RSA.Params,∀ P E : Machine,
    (machine rp P E).cost≤K*(rp.primeBits+rp.e.size+P.cost+E.cost+1)^d := by
  obtain ⟨K,d,h⟩ := SAEPInstancePredictor.uniform
  refine ⟨500000*K,d+1,?_⟩;intro rp P E
  let x := rp.primeBits+rp.e.size+P.cost+E.cost+1
  have bound : rp.primeBits+rp.e.size+P.cost+1≤x := by dsimp [x];omega
  have e : E.cost≤x := by dsimp [x];omega
  apply (Machine.cost_andThenLin_le_mul ..).trans
  calc _ ≤ 500000*(K*x^d)*x := Nat.mul_le_mul (Nat.mul_le_mul_left _ ((h rp P).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bound _)))) e
       _ = _ := by change _=_*x^(d+1);rw [pow_succ];ac_rfl
end Foundations.SAEPDriverTransfer
