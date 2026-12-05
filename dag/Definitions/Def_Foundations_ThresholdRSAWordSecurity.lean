import Definitions.Def_Foundations_ThresholdRSACPAWord
import Definitions.Def_Foundations_CramerShoup_Kit

/-! A single costed ordinary RSA adversary for the two-bit threshold gap.
Averaging fixes the same two bounded positive masks in both experiments.
The reduction is from an explicitly compiled uniform-cost family. This
per-public-modulus bound includes the bounded mask setup loss. -/
namespace Foundations.ThresholdRSAWordSecurity
open SigabaNeo Cslib.Probability.PMF ThresholdRSACPAWord
open ThresholdRSAWordPort (attacker)
open ThresholdRSAIntervalTape (offsets)
variable {n : ℕ} [NeZero n]

theorem reduction (A : Machine 2) (rp : RSA.Params) (b e d W B : ℕ) (i : Fin 3)
    (hw : n<2^(2*rp.primeBits)) (hn : 1<n) (he : rp.e≠0) (hk : n^2<2^e) (hW : 2*n^2≤2^W)
    (key : ∀ x : ZMod n,(x^rp.e)^d=x) :
    ∃ z : Fin 2 → ZMod (n^2), let k := offsets z
      (attacker A (cap rp) rp n b e i k).cost≤
        ThresholdRSAWordCost.overhead A.time (cap rp) (ThresholdRSAWordCost.localCost rp b e)*A.cost ∧
      |real A rp n d e i false-real A rp n d e i true|≤
        |((trial A rp n b e i false k) true).toReal-((trial A rp n b e i true k) true).toReal|+
          2*((d:ℝ)/n^2+A.time*n/2^b+2*(n:ℝ)^2/2^B) := by
  let T := fun (bit : Bool) (v : Fin 2 → ZMod (n^2)) => trial A rp n b e i bit (offsets v)
  let gap := fun v => |(T false v true).toReal-(T true v true).toReal|
  obtain ⟨z,_,maximal⟩ := Finset.exists_max_image Finset.univ gap Finset.univ_nonempty
  refine ⟨z,ThresholdRSAWordCost.cost ..,?_⟩
  have avg := CSKit.abs_outer_bind_sub_le (LinearSigma.draws (n^2) B 2) (T false) (T true)
    ({true} : Set Bool) (fun v _ => by simpa only [PMF.toOuterMeasure_apply_singleton] using maximal v (Finset.mem_univ _))
  simp only [PMF.toOuterMeasure_apply_singleton] at avg
  have run (bit : Bool) : reduced A rp n b e W B i bit =
      (((LinearSigma.draws (n^2) B 2).bind (T bit)) true).toReal := by
    unfold reduced
    rw [ThresholdRSAIntervalTape.law hW, PMF.bind_map]
    simp only [Function.comp_def, ThresholdRSAIntervalTape.read_mask hW,T]
  have bound := advantage A rp b e d W B i hw hn he hk hW key
  rw [run false,run true] at bound
  exact bound.trans (add_le_add_left avg _)

end Foundations.ThresholdRSAWordSecurity
