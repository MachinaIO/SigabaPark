import Definitions.Def_Foundations_SAEPUnsignedDecoder
import Definitions.Def_Foundations_SAEPInstanceTransfer

/-! Two full-width random words suffice for RSA blinding. Every pair of
units occurs with mass at least one sixty-fourth of its ideal mass.
Nonunit draws can be evaluated by the same total public arithmetic. -/
namespace Foundations.SAEPDyadicBlinders
open SigabaNeo Cslib ROM RSA SAEPInstanceTransfer SAEPBlindPredictor SAEPBlindAverage
open scoped ENNReal

noncomputable def coins (N : ℕ) := uniformBelow (2^N.size)

theorem unit_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (diff : p≠q) (x : ℕ) :
    RSAHashBridge.uniformUnit (p*q) x≤8*coins (p*q) x := by
  let N := p*q
  have hn : 1<N := by dsimp [N];nlinarith [hp.two_le,hq.two_le]
  have lo := Nat.lt_size_self N
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero ((Nat.size_pos.mpr (by omega : 0<N)).ne')
  have half : 2^j≤N := Nat.lt_size.mp (by omega)
  have hi : 2^N.size≤2*N := by rw [hj,pow_succ];omega
  change RSAHashBridge.uniformUnit N x≤8*coins N x
  by_cases hx : x<N
  · apply (RSAHashBridge.pointwise hp hq diff x).trans
    change 4*uniformBelow N x≤8*uniformBelow (2^N.size) x
    rw [RSATDF.uniformBelow_apply_of_lt hx,RSATDF.uniformBelow_apply_of_lt (hx.trans lo)]
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
    rw [←div_eq_mul_inv,←div_eq_mul_inv]
    apply (div_le_div_iff₀ (by exact_mod_cast (show 0<N by omega))
      (by exact_mod_cast (show 0<2^N.size by positivity))).mpr
    have : ((2^N.size:ℕ):ℝ)≤2*N := by exact_mod_cast hi
    linarith
  · simp [RSAHashBridge.uniformUnit,hn,Probability.PMF.uniformOfFinset_apply,RSAHashBridge.units,hx]

noncomputable def round (N e k W : ℕ) [NeZero N] (P : ZMod N → PMF ℕ)
    (y : ZMod N) (u v : ℕ) : PMF Word :=
  let b := (u : ZMod N)
  let a := (v : ZMod N)*b⁻¹
  let z := b^e*y
  (P z).bind fun r => (P (a^e*z)).map fun (s : ℕ) =>
    let d := (a*r-s)*((2:ZMod N)^k)⁻¹
    let res := SAEPUnsignedDecoder.decoder N a.val d.val (SAEPTwoBlocks.bound N k)
    output W (res.map fun j => b⁻¹*((r+2^k*j:ℕ):ZMod N))

theorem round_unit (N e k W : ℕ) [NeZero N] (P : ZMod N → PMF ℕ)
    (y : ZMod N) (b c : (ZMod N)ˣ) :
    round N e k W P y (RSAHashBridge.encodeUnit N b) (RSAHashBridge.encodeUnit N c)=
      (predict P y e k b (ratio b c)).map (output W) := by
  simp only [round,RSAHashBridge.encodeUnit,ZMod.natCast_zmod_val,ZMod.inv_coe_unit,
    predict,first,second,ratio,PMF.map_bind,PMF.map_comp,Function.comp_def]
  apply Probability.PMF.bind_congr_on_support;intro r _
  apply Probability.PMF.map_congr_on_support;intro s _
  let a := ratio b c
  let d := (a*r-s)*((2:ZMod N)^k)⁻¹
  let B := SAEPTwoBlocks.bound N k
  have eq := SAEPUnsignedDecoder.decode_law N a.val d.val B (NeZero.pos N)
  unfold finish SAEPRecoverRSA.decode
  dsimp only at *
  dsimp only [a,d,B,ratio] at eq
  rw [←eq]
  generalize SAEPUnsignedDecoder.decoder .. = result
  cases result <;> simp

noncomputable def finiteRun (rp : RSA.Params) (b : ℕ) (P : Predictor) (N y : ℕ) : PMF Word :=
  if h : N=0 then PMF.pure [] else
    letI : NeZero N := ⟨h⟩
    (coins N).bind fun u => (coins N).bind fun v =>
      round N rp.e (N.size-1-b) (2*rp.primeBits) (P N) y u v

theorem compare (rp : RSA.Params) (b p q : ℕ) (P : Predictor)
    (hp : p.Prime) (hq : q.Prime) (diff : p≠q) (y : ℕ) (z : Word) :
    run rp b P (p*q) y z≤64*finiteRun rp b P (p*q) y z := by
  let N := p*q
  have hn : 1<N := by dsimp [N];nlinarith [hp.two_le,hq.two_le]
  have nz : N≠0 := by omega
  letI : NeZero N := ⟨nz⟩
  let V := fun u v => round N rp.e (N.size-1-b) (2*rp.primeBits) (P N) y u v
  have ideal : run rp b P N y=(RSAHashBridge.uniformUnit N).bind
      (fun u => (RSAHashBridge.uniformUnit N).bind (V u)) := by
    rw [run,dif_neg nz,RSAHashBridge.unitLaw N hn]
    simp [experiment,SAEPBlindUnits.units,PMF.bind_map,PMF.map_bind,V,round_unit,Function.comp_def]
  change run rp b P N y z≤64*finiteRun rp b P N y z
  rw [ideal,finiteRun,dif_neg nz]
  simp only [PMF.bind_apply,←ENNReal.tsum_mul_left]
  apply tsum_le_tsum;intro u
  apply tsum_le_tsum;intro v
  calc _ ≤ (8*coins N u)*((8*coins N v)*V u v z) :=
            mul_le_mul' (unit_le hp hq diff _) (mul_le_mul_left (unit_le hp hq diff _) _)
       _ = _ := by dsimp [V];ring

theorem transfer (rp : RSA.Params) (keys : (primePairs rp.primeBits rp.e).Nonempty)
    (b L : ℕ) (hl : 0<L) (large : 4*L≤b)
    (margin : ∀ pq∈primePairs rp.primeBits rp.e,(2*L+1)*b≤L*(pq.1*pq.2).size)
    (P : Predictor) (B : Machine)
    (realizes : ∀ pq∈primePairs rp.primeBits rp.e,∀ y,y<pq.1*pq.2 →
      B.run (rsaWord rp (pq.1*pq.2) y)=finiteRun rp b P (pq.1*pq.2) y) :
    (∑' pq,modLaw rp keys pq * prediction rp b P (pq.1*pq.2)^2) ≤
      256*mass B (rsaInstances rp)+128/(2:ℝ≥0∞)^(b/L) := by
  apply (dominated_transfer rp keys b L hl large margin P B 64 ?_).trans_eq
  · ring
  · intro pq hk y hy z
    rw [realizes pq hk y hy]
    obtain ⟨hp,hq,hd,_,_⟩ := RSATDF.MachAssembly.primePairs_facts hk
    exact compare rp b pq.1 pq.2 P hp hq hd y z
end Foundations.SAEPDyadicBlinders
