import Definitions.Def_Foundations_RSAUnitLift
import Definitions.Def_Foundations_RSARevealInversionLaw

/-! # Exact RSA inversion advantage of the adaptive reveal client on all residues
The public challenge is decoded into the retry sampler's two fields on units.
On nonunits, including zero, the public recovery branch runs before any retry.
Both branches use only the public RSA challenge. -/
namespace Foundations.RSARevealAllResidues
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSAHashStages RSAHashWires RSATDF
open RSA RSATDF.MachCommon
open scoped ENNReal
noncomputable def raw (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T : ℕ) (ms : List Bool) :=
  (route (RSAUnitPrepare.widths rp) (tuple [.reg 2,.reg 3])).M.andThenLin (RSARevealInverter.inverter A rp bs b T ms)
noncomputable def machine (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T : ℕ) (ms : List Bool) :=
  (RSAUnitPrepare.reduce rp bs (raw A rp bs b T ms)).M

theorem adapt (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T n y : ℕ) (ms : List Bool) :
    (raw A rp bs b T ms).run (RSA.rsaWord rp n y)=
      (RSARevealInverter.inverter A rp bs b T ms).run (RSABlinderTrial.input (2*rp.primeBits) n y) := by
  let vs:=[unary rp.primeBits,RSA.natWord rp.e.size rp.e,toBits (2*rp.primeBits) n,toBits (2*rp.primeBits) y]
  have src : RSA.rsaWord rp n y=encodeTuple vs := by simp [RSA.rsaWord,RSA.paramsWords,vs,natWord_eq_toBits]
  have lens : vs.map List.length=RSAUnitPrepare.widths rp := by simp [vs,RSAUnitPrepare.widths,unary,RSA.natWord]
  rw [raw,Machine.run_andThenLin,src,route_run _ _ _ lens,PMF.pure_bind]
  simp [eval_tuple,eval,vs,RSABlinderTrial.input]

noncomputable def score (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T n x : ℕ) (ms : List Bool) :=
  if x.Coprime n then
    (RSARevealInversionLaw.experiment A rp bs b T n (x^rp.e%n) ms) (toBits (2*rp.primeBits) x)
  else (1 : ℝ≥0∞)

attribute [local irreducible] machine raw Machine.run Machine.andThenLin RSARevealInverter.inverter
theorem point (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T p q x : ℕ) (ms : List Bool)
    (ha : RSA.Admissible rp) (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (hx : x<p*q) (small : b<p*q) :
    RSAUnitAverage.gain rp (machine A rp bs b T ms) (p*q) x=score A rp bs b T (p*q) x ms := by
  rw [machine,RSAUnitLift.point rp bs hb hg ha _ _ _ _ hpq hx,score]
  split
  · obtain ⟨hp,hq,_,_,hw⟩:=MachAssembly.primePairs_facts hpq
    have hn : 1<p*q := by nlinarith [hp.two_le,hq.two_le]
    rw [RSAUnitAverage.gain,adapt,RSARevealInversionLaw.whole _ _ _ _ _ _ _ _ hn hw (Nat.mod_lt _ (by omega)) small,natWord_eq_toBits]
  · rfl

attribute [local irreducible] RSARevealInversionLaw.experiment score Machine.solveProb
set_option maxHeartbeats 70000 in
theorem average (rp : RSA.Params) (M : Machine) (f : ℕ → ℕ → ℝ≥0∞)
    (keys : (RSA.primePairs rp.primeBits rp.e).Nonempty)
    (pointwise : ∀ pq∈RSA.primePairs rp.primeBits rp.e,∀ x<pq.1*pq.2,
      RSAUnitAverage.gain rp M (pq.1*pq.2) x=f (pq.1*pq.2) x) :
    M.solveProb (RSA.rsaInstances rp)=(∑' pq,RSA.modLaw rp keys pq*RSAUnitAverage.mean (uniformBelow (pq.1*pq.2)) (f (pq.1*pq.2))).toReal := by
  unfold Machine.solveProb
  apply congrArg ENNReal.toReal
  change (∑' z, RSA.rsaInstances rp z * (M.run z.1).toOuterMeasure z.2)=_
  rw [RSA.rsaInstances,dif_pos keys,NumberKit.tsum_bind_mul]
  apply tsum_congr;intro pq
  by_cases hk : pq∈(RSA.modLaw rp keys).support
  · have hpq : pq∈RSA.primePairs rp.primeBits rp.e := by
      simpa [RSA.modLaw,Probability.PMF.mem_support_uniformOfFinset_iff] using hk
    rw [NumberKit.tsum_map_mul]
    congr 1
    apply tsum_congr;intro x
    by_cases hx : x<pq.1*pq.2
    · simp only [PMF.toOuterMeasure_apply_singleton]
      exact congrArg (_ * ·) (pointwise pq hpq x hx)
    · obtain ⟨hp,hq,_,_,_⟩:=MachAssembly.primePairs_facts hpq
      have pos : 1≤pq.1*pq.2 := by nlinarith [hp.two_le,hq.two_le]
      simp [uniformBelow_eq pos,Probability.PMF.uniformOfFinset_apply,hx]
  · simp [(PMF.apply_eq_zero_iff ..).2 hk]

theorem advantage (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T : ℕ) (ms : List Bool)
    (ha : RSA.Admissible rp) (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (keys : (RSA.primePairs rp.primeBits rp.e).Nonempty)
    (small : ∀ pq∈RSA.primePairs rp.primeBits rp.e,b<pq.1*pq.2) :
    (machine A rp bs b T ms).solveProb (RSA.rsaInstances rp)=
      (∑' pq, RSA.modLaw rp keys pq * RSAUnitAverage.mean (uniformBelow (pq.1*pq.2))
        (fun x => score A rp bs b T (pq.1*pq.2) x ms)).toReal := by
  apply average rp (machine A rp bs b T ms) (fun n x => score A rp bs b T n x ms) keys
  intro pq hpq x hx
  exact point A rp bs b T pq.1 pq.2 x ms ha hg hb hpq hx (small pq hpq)
end Foundations.RSARevealAllResidues
