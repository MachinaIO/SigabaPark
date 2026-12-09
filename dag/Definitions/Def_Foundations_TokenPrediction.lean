import Definitions.Def_Foundations_PRFOutputBlocksReduction
import Definitions.Def_Foundations_ModArith
import Definitions.Def_Foundations_GlueP_Bounded
open SigabaNeo
/-! Boneh–Shoup Theorem 18.4, p. 735. Give the adversary exactly q prior tokens and compare its reply against the next hidden token. Arbitrary-length replies are supported. The PRF-to-block-generator compiler supplies the standard oracle machine, and the comparison machine accounts for the adversary and encoding costs. -/
namespace Foundations.TokenPrediction
open SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM GlueP GGMHM ElGamalM SchnorrM.SchnorrImpl
abbrev Word := List Bool
def routeP (p z m : ℕ) : Prog 42 := dropL 0 p ⨾ rd 1 (z+m) [] ⨾ mvL 2 1 z ⨾ frmN 41 2 z ⨾ frmN 41 1 m
def compareP (m : ℕ) : Prog 42 := mvL 1 0 (2*m+1) ⨾ .prim (.eq 1 0 41)
def inputCap (p z m : ℕ) := p+2*(z+m)+1
def midCap (z m : ℕ) := 2*(z+m)+2
def endCap (a m : ℕ) := 2*(a+m)+2
noncomputable def route (p z m : ℕ) := boundedM (routeP p z m) (inputCap p z m)
noncomputable def cmp (a m : ℕ) := boundedM (compareP m) (endCap a m)
noncomputable def test (p z m : ℕ) (A : Machine) :=
  (route p z m).andThenLin ((Carry.onFirst A (midCap z m)).andThenLin (cmp A.time m))
theorem rs (p z m : ℕ) : (routeP p z m).LoopFree ∧ (routeP p z m).CoinFree :=
  ⟨⟨lf_dropL ..,lf_rd ..,lf_mvL ..,lf_frmN ..,lf_frmN ..⟩,
    cf_seq (cf_dropL ..) (cf_seq (cf_rd ..) (cf_seq (cf_mvL ..) (cf_seq (cf_frmN ..) (cf_frmN ..))))⟩
theorem cs (m : ℕ) : (compareP m).LoopFree ∧ (compareP m).CoinFree :=
  ⟨⟨lf_mvL ..,trivial⟩,cf_seq (cf_mvL ..) rfl⟩
theorem route_run (pw x y : Word) (z m : ℕ) (hx : x.length=z) (hy : y.length=m) :
    (route (frame pw).length z m).run (encodeTuple [pw,x++y]) = PMF.pure (frame x ++ frame y) := by
  subst z;subst m
  rw [route,run_boundedM _ (rs ..).1 (rs ..).2,List.take_of_length_le (by simp [inputCap,encodeTuple_cons,encodeTuple_nil];omega)]
  rw [routeP,run_seq,run_dropL,run_seq,run_rd (show (1:Fin 42)≠0 by decide) _ (x++y) [] [] (by simp [inputStore,encodeTuple_cons,encodeTuple_nil]) _ (by simp)]
  simp [run_seq,run_mvL (show (2:Fin 42)≠1 by decide),inputStore,run_frmN (show (41:Fin 42)≠2 by decide),
    run_frmN (show (41:Fin 42)≠1 by decide)]
theorem cmp_run (a m : ℕ) (g y : Word) (hg : g.length≤a) (hy : y.length=m) :
    (cmp a m).run (frame g ++ frame y) = PMF.pure [decide (g=y)] := by
  let v := frame g ++ frame y
  have len : v.length=2*g.length+2*m+2 := by simp [v,hy];omega
  have eq : v.take (2*m+1) = v.drop (2*m+1) ↔ g=y := by
    constructor
    · intro h
      have l := congrArg List.length h
      simp only [List.length_take,List.length_drop,len] at l
      have lg : g.length=m := by omega
      have a : (frame g).length=2*m+1 := by simp [lg]
      have he : encodeTuple [g] = encodeTuple [y] := by simpa [v,←a,encodeTuple_single] using h
      simpa using encodeTuple_injective he
    · rintro rfl
      have hl : (frame g).length=2*m+1 := by simp [hy]
      simp [v,←hl]
  rw [cmp,run_boundedM _ (cs ..).1 (cs ..).2,List.take_of_length_le (by simp [endCap,hy];omega)]
  change PMF.pure (run (compareP m) (inputStore 0 v) 41) = _
  simp [compareP,run_seq,run_mvL (show (1:Fin 42)≠0 by decide),run_prim,inputStore,Prim.apply,eq]
theorem test_run (A : Machine) (pw x y : Word) (z m : ℕ) (hx : x.length=z) (hy : y.length=m) :
    (test (frame pw).length z m A).run (encodeTuple [pw,x++y]) =
      (A.run x).map (fun g => [decide (g=y)]) := by
  rw [test,Machine.run_andThenLin,route_run _ _ _ _ _ hx hy,PMF.pure_bind,Machine.run_andThenLin,
    Carry.run_onFirst _ _ _ _ (by simp [midCap,hx,hy];omega), PMF.bind_map,← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  exact fun g hg => cmp_run _ _ _ _ (length_le_time_of_mem A x g hg) hy

def wire (n k : ℕ) := (GGMHM.KM+6*3^42*65*241)*(n+k+2)^2
def bound (p z m a : ℕ) := 500000*wire (inputCap p z m) (routeP p z m).pcount *
  (500000*(Carry.onFirstFactor (midCap z m)*a)*wire (endCap a m) (compareP m).pcount)
theorem cost (p z m : ℕ) (A : Machine) : (test p z m A).cost ≤ bound p z m A.cost := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_boundedM_le _ (rs ..).1 _))
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (Carry.cost_onFirst_le ..))
  apply (cost_boundedM_le _ (cs ..).1 _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  have hh := MLoop.time_le_cost A
  unfold endCap;omega
open Cslib
/-- A predictor receives the observed prefix only. The hidden final block is kept
by the challenger until its output is compared. All predictor outputs are allowed. -/
noncomputable def predict (A : Machine) (z : ℕ) (stream : PMF Word) : PMF Word :=
  stream.bind fun r => (A.run (r.take z)).map fun g => [decide (g=r.drop z)]

theorem sample_law (pw : Word) (z m : ℕ) (A : Machine) (stream : PMF Word)
    (lengths : ∀ r∈stream.support,r.length=z+m) :
    (test (frame pw).length z m A).acceptProb (stream.map fun r => encodeTuple [pw,r]) =
      (predict A z stream [true]).toReal := by
  unfold Machine.acceptProb predict
  rw [PMF.bind_map]
  congr 2
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  have h := test_run A pw (r.take z) (r.drop z) z m
    (by simp [lengths r hr]) (by simp [lengths r hr])
  simpa using h
theorem ideal (A : Machine) (z m : ℕ) :
    predict A z (uniformWord (z+m)) [true] ≤ (1:ENNReal)/2^m := by
  have swap (x : Word) (hx : x.length=z) :
      ((uniformWord m).bind fun y => (A.run ((x++y).take z)).map fun g => [decide (g=(x++y).drop z)]) =
        (A.run x).bind fun g => (uniformWord m).map fun y => [decide (g=y)] := by
    simp only [← hx,List.take_left,List.drop_left,PMF.map]
    exact PMF.bind_comm ..
  have atom (g : Word) : ((uniformWord m).map fun y => [decide (g=y)]) [true] = uniformWord m g := by
    classical
    rw [PMF.map_apply,tsum_eq_single g]
    · simp
    · intro j hj; simp [Ne.symm hj]
  have b (μ : PMF Word) (f : Word → PMF Word) (d : ENNReal) (hh : ∀ x ∈ μ.support, f x [true] ≤ d) :
      (μ.bind f) [true] ≤ d := by
    rw [PMF.bind_apply]
    calc _ ≤ ∑' x, μ x*d := by
               apply tsum_le_tsum;intro x
               by_cases h : x∈μ.support
               · exact mul_le_mul_right (hh x h) _
               · simp [(PMF.apply_eq_zero_iff ..).mpr h]
         _ = _ := by rw [ENNReal.tsum_mul_right,PMF.tsum_coe,one_mul]
  rw [predict,show uniformWord (z+m) = _ from BitString.uniformList_add z m,PMF.bind_bind]
  apply b;intro x hx
  rw [PMF.bind_map]
  rw [show (fun a => ((A.run (a.take z)).map fun g => [decide (g=a.drop z)])) ∘ (x++·) =
      (fun y => (A.run ((x++y).take z)).map fun g => [decide (g=(x++y).drop z)]) from rfl,swap x (BitString.length_of_mem_support_uniformList hx)]
  apply b;intro g _;rw [atom];exact BitString.uniformList_apply_le m g

open SigabaNeo.Lattices.Algo
theorem recover (n i : ℕ) : PRF.funWord (PRF.wordFun n (toBits n i))=toBits n i := by
  have aux (x : Word) (m : ℕ) (hx : x.length=m) : PRF.funWord (PRF.wordFun m x)=x := by
    subst m;exact PRF.funWord_wordFun x
  exact aux _ _ (length_toBits ..)
def counters (n t : ℕ) (ht : t ≤ 2^n) : Fin t ↪ (Fin n → Bool) where
  toFun i := PRF.wordFun n (toBits n i.val)
  inj' := by
    intro i j h
    have e := congrArg PRF.funWord h
    simp only [recover] at e
    have v := congrArg val e
    exact Fin.ext (by simpa only [ModArith.toBits_lt_val (i.isLt.trans_le ht),ModArith.toBits_lt_val (j.isLt.trans_le ht)] using v)
noncomputable def stream (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (q : ℕ) (ht : q+1≤2^p.inLen) :=
    let e := counters p.inLen (q+1) ht
    (uniformWord p.keyLen).bind fun k => PRG.gen (PRFOutputBlocks.params s p (q+1))
      (PRFOutputBlocks.Generator.impl s p I (q+1) e) k
theorem issued_stream (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (q : ℕ) (ht : q+1≤2^p.inLen) :
    stream s p I q ht = (uniformWord p.keyLen).bind fun k => PRFOutputBlocks.collect p (PRF.eval p I k)
        (List.ofFn fun i : Fin (q+1) => toBits p.inLen i.val) := by
  unfold stream
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  rw [PRFOutputBlocks.Generator.run_generator _ _ _ _ _ _ (BitString.length_of_mem_support_uniformList hk)]
  apply congrArg (PRFOutputBlocks.collect p (PRF.eval p I k))
  change List.ofFn (fun i : Fin (q+1) => PRF.funWord (PRF.wordFun p.inLen (toBits p.inLen i.val))) = _
  simp only [recover]
noncomputable def factor (s : ℕ) (p : PRF.Params) (q : ℕ) (ht : q+1≤2^p.inLen) :=
    PRFOutputBlocks.Reduction.factor s p (q+1) (counters p.inLen (q+1) ht)

theorem fresh (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (q : ℕ) (ht : q+1≤2^p.inLen)
    (hf : PRF.WellFormed p I) (hs : PRF.Secure p I) (hbits : 2^s*factor s p q ht ≤ 2^p.secBits)
    (A : Machine) :
    let g := PRFOutputBlocks.params s p (q+1)
    let z := q*p.outLen
    let c := bound (frame (PRG.paramsWord g)).length z p.outLen A.cost
    (predict A z (stream s p I q ht) [true]).toReal ≤ 1/(2:ℝ)^p.outLen + Real.sqrt (c/(2:ℝ)^s) := by
  let g := PRFOutputBlocks.params s p (q+1)
  let e := counters p.inLen (q+1) ht
  let J := PRFOutputBlocks.Generator.impl s p I (q+1) e
  let z := q*p.outLen
  let pw := PRG.paramsWord g
  let T := test (frame pw).length z p.outLen A
  have out : g.outLen=z+p.outLen := by simp [g,z,PRFOutputBlocks.params,Nat.succ_mul]
  have wf := PRFOutputBlocks.Generator.wellFormed s p I (q+1) e hf
  have len : ∀ r∈(stream s p I q ht).support, r.length=z+p.outLen := by
    intro r hr
    obtain ⟨k,hk,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
    exact (wf _ (BitString.length_of_mem_support_uniformList hk) _ hr).trans out
  have he : PRG.realInstance g J = (stream s p I q ht).map (fun r => encodeTuple [pw,r]) := by
    simp [PRG.realInstance,stream,g,J,e,pw,PRG.challengeWord,PRFOutputBlocks.params,PMF.map_bind]
    rfl
  have h := PRFOutputBlocks.Reduction.secure s p I (q+1) e hf hs hbits T
  change (2:ℝ)^s*(T.acceptProb (PRG.realInstance g J)-T.acceptProb (PRG.idealInstance g))^2 ≤ T.cost at h
  rw [he,sample_law pw z p.outLen A _ len] at h
  have ie : PRG.idealInstance g = (uniformWord (z+p.outLen)).map (fun r => encodeTuple [pw,r]) := by
    simp [PRG.idealInstance,PRG.challengeWord,out,pw]
    rfl
  rw [ie,sample_law pw z p.outLen A _ (fun r hr => BitString.length_of_mem_support_uniformList hr)] at h
  have hi := ENNReal.toReal_mono (by finiteness) (ideal A z p.outLen)
  simp only [ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_pow,ENNReal.toReal_ofNat] at hi
  have hc : (T.cost : ℝ) ≤ bound (frame pw).length z p.outLen A.cost := by exact_mod_cast cost (frame pw).length z p.outLen A
  have hd : ((predict A z (stream s p I q ht) [true]).toReal-(predict A z (uniformWord (z+p.outLen)) [true]).toReal)^2 ≤ (bound (frame pw).length z p.outLen A.cost : ℝ)/2^s := (le_div_iff₀ (show 0<(2:ℝ)^s by positivity)).mpr (by simpa [mul_comm] using h.trans hc)
  have sq := Real.le_sqrt_of_sq_le hd
  dsimp only;change _ ≤ 1/(2:ℝ)^p.outLen + Real.sqrt ((bound (frame pw).length z p.outLen A.cost : ℝ)/2^s)
  linarith

end Foundations.TokenPrediction
