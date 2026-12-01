import Definitions.Def_Foundations_ThresholdRSASplitAdaptive

/-! A single ordinary left/right tape adversary for two-server split RSA
over all residues and any randomized symmetric body machine. A positive
mask is fixed by averaging over the same public interval for both bits. -/
set_option maxHeartbeats 1000000
namespace Foundations.ThresholdRSASplitGame
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Cslib.Probability Cslib.Probability.PMF
open ThresholdRSASplitPayload ThresholdRSASplitAdaptive
open scoped ENNReal
variable {n : ℕ} [NeZero n]

noncomputable def lr (rp : RSA.Params) (L : ℕ) (F : Machine) (bit : Bool) : Fin 1 × Word → StateT Unit PMF Word :=
  fun q s => (uniformOfFintype (ZMod n)).bind fun x =>
    (F.run (encodeTuple [toBits (2*rp.primeBits) x.val,pad L (if bit then q.2.drop L else q.2)])).map
      (fun ct => (out ct (encodeTuple [toBits (2*rp.primeBits) (x^rp.e).val]),s))
def cap (rp : RSA.Params) (F : Machine) := 2*F.time+4*rp.primeBits+2
theorem fit (rp : RSA.Params) (L : ℕ) (F : Machine) (bit : Bool) (w : Word) (s : Unit)
    (y : Word × Unit) (hy : y∈(lr (n:=n) rp L F bit (0,w) s).support) : y.1.length≤cap rp F := by
  obtain ⟨x,_,h⟩ := (PMF.mem_support_bind_iff ..).mp hy
  obtain ⟨ct,hct,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  have hc := ElGamalM.length_le_time_of_mem F _ ct hct
  simp [cap,out,encodeTuple_cons,encodeTuple_nil];omega

noncomputable def prob (μ : PMF (Word × Unit)) := ((μ.map (fun y => decide (y.1=[true]))) true).toReal
theorem range_prob (μ : PMF (Word × Unit)) : 0≤prob μ ∧ prob μ≤1 :=
  ⟨ENNReal.toReal_nonneg,by simpa [prob] using (ENNReal.toReal_mono (by simp : (1:ℝ≥0∞)≠⊤) ((μ.map (fun y => decide (y.1=[true]))).coe_le_one true))⟩
noncomputable def honest (A : Machine 2) (rp : RSA.Params) (d e L : ℕ) (i : Fin 2) (F : Machine) (bit : Bool) (z : ℤ) :=
  prob (A.runWith (host (n:=n) (lr (n:=n) rp L F bit) rp d L i z F) (encodeTuple (keyFields e z)) ())
noncomputable def real (A : Machine 2) (rp : RSA.Params) (d e L : ℕ) (i : Fin 2) (F : Machine) (bit : Bool) :=
  ThresholdRSASplit.testShare n (if i=0 then 0 else d) (honest (n:=n) A rp d e L i F bit)
noncomputable def ordinary (A : Machine 2) (rp : RSA.Params) (b e L : ℕ) (i : Fin 2) (F : Machine) (bit : Bool) (z : ℤ) :=
  prob ((attacker A (cap rp F) rp n b e L i z F).runWith (lr (n:=n) rp L F bit) (encodeTuple (keyFields e z)) ())

theorem per (A : Machine 2) (rp : RSA.Params) (b d e L : ℕ) (i : Fin 2) (F : Machine) (bit : Bool) (z : ℤ)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : z.natAbs<2^e) (key : ∀ y : ZMod n,(y^rp.e)^d=y) :
    |honest (n:=n) A rp d e L i F bit z-ordinary (n:=n) A rp b e L i F bit z|≤ (A.time:ℝ)*(n/2^b) := by
  have h := (adaptive A (cap rp F) rp b d e L i z F hw hn he hk key (lr (n:=n) rp L F bit)
    (fit (n:=n) rp L F bit) (encodeTuple (keyFields e z)) ()).symm.map (fun y => decide (y.1=[true]))
  have cast : ENNReal.ofReal ((A.time:ℝ)*(n/2^b))=A.time*((n:ℝ≥0∞)/2^b) := by
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_div_of_pos (by positivity)]
    simp [ENNReal.ofReal_pow (by positivity : (0:ℝ)≤2)]
  rw [←cast] at h
  simpa only [honest,ordinary,prob,PMF.toOuterMeasure_apply_singleton] using
    h.abs_toReal_sub_le (by positivity) ({true} : Set Bool)

private theorem average (f g : ℤ → ℝ) (K : ℝ)
    (h : ∀ j∈Finset.range (n^2),|f ((j:ℤ)+1)-g ((j:ℤ)+1)|≤K) :
    |ThresholdRSASplit.testShare n 0 f-ThresholdRSASplit.testShare n 0 g|≤K := by
  have hn : 0<(n:ℝ) := by exact_mod_cast NeZero.pos n
  unfold ThresholdRSASplit.testShare
  simp only [Nat.cast_zero,sub_zero,←sub_div,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ)),←Finset.sum_sub_distrib]
  apply (div_le_iff₀ (by positivity)).2
  calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
       _ ≤ ∑ _j∈Finset.range (n^2),K := Finset.sum_le_sum h
       _ = _ := by simp [mul_comm]

theorem security (A : Machine 2) (rp : RSA.Params) (b d e L : ℕ) (i : Fin 2) (F : Machine)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : n^2<2^e) (key : ∀ y : ZMod n,(y^rp.e)^d=y) :
    ∃ j<n^2, let z : ℤ := (j:ℤ)+1
      |real (n:=n) A rp d e L i F false-real (n:=n) A rp d e L i F true|≤
      |ordinary (n:=n) A rp b e L i F false z-ordinary (n:=n) A rp b e L i F true z|+
      2*((d:ℝ)/n^2+A.time*(n/2^b)) := by
  let H := honest (n:=n) A rp d e L i F
  let T := ordinary (n:=n) A rp b e L i F
  let av := ThresholdRSASplit.testShare n 0
  let gap (j : ℕ) := |T false ((j:ℤ)+1)-T true ((j:ℤ)+1)|
  obtain ⟨j,hj,maxi⟩ := Finset.exists_max_image (Finset.range (n^2)) gap (Finset.nonempty_range_iff.mpr (by positivity))
  have delta (bit : Bool) : |real (n:=n) A rp d e L i F bit-av (T bit)|≤(d:ℝ)/n^2+A.time*(n/2^b) := by
    have sh : |real (n:=n) A rp d e L i F bit-av (H bit)|≤(d:ℝ)/n^2 := by
      by_cases hi : i=0
      · simp [real,H,av,hi];positivity
      · simpa [real,av,hi,H] using ThresholdRSAThree.shift_bound n d (by omega) (H bit) (fun z => range_prob _)
    apply (abs_sub_le _ (av (H bit)) _).trans (add_le_add sh ?_)
    apply average
    intro a ha
    exact per A rp b d e L i F bit _ hw hn he (by
      have := Finset.mem_range.mp ha
      change Int.natAbs ((a:ℤ)+1)<2^e
      exact_mod_cast (by omega : a+1<2^e)) key
  refine ⟨j,Finset.mem_range.mp hj,?_⟩
  have mid := average (n:=n) (T false) (T true) (gap j) (fun a ha => maxi a ha)
  have h1 := abs_sub_le (real (n:=n) A rp d e L i F false) (av (T false)) (real (n:=n) A rp d e L i F true)
  have h2 := abs_sub_le (av (T false)) (av (T true)) (real (n:=n) A rp d e L i F true)
  rw [abs_sub_comm (av (T true))] at h2
  change _≤gap j+_ 
  dsimp only [av] at h1 h2
  change |real (n:=n) A rp d e L i F false-real (n:=n) A rp d e L i F true|≤gap j+_
  linarith [delta false,delta true]
end Foundations.ThresholdRSASplitGame
