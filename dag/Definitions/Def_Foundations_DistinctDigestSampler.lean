import Definitions.Def_Foundations_DistinctDigest
import SigabaNeoStd.Machines.FromPTM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Sampling

/-! Lemma 8.2, p. 294, on bit strings. Serialize the independent random
messages as a single fair-coin tape. The sampler has exact cost k*n+31.
The event tests a genuine collision on two distinct sampled messages. -/
namespace Foundations.DistinctDigestSampler
open SigabaNeo Cslib Turing Probability.PMF DistinctDigest

noncomputable def machine (k n : ℕ) : Machine := Machine.ofPTM MultiTapePTM.uniformListMachine (k*n+1)

def blocks (k n : ℕ) : (Fin (k*n) → Bool) ≃ (Fin k → Fin n → Bool) where
  toFun := fun a i j => a (finProdFinEquiv (i,j))
  invFun := fun v t => v (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  left_inv := fun a => by funext t; exact congrArg a (finProdFinEquiv.apply_symm_apply t)
  right_inv := fun v => by funext i j; simp

def decode (k n : ℕ) (w : List Bool) : Fin k → Fin n → Bool :=
  blocks k n (fun i => w[i.val]?.getD false)

theorem law (k n : ℕ) :
    ((machine k n).run (unary (k*n))).map (decode k n) = iid (uniformOfFintype (Fin n → Bool)) k := by
  have raw : (machine k n).run (unary (k*n)) = uniformWord (k*n) := by
    rw [machine,Machine.run_ofPTM]
    simpa [unary] using MultiTapePTM.eval_uniformListMachine (List.replicate (k*n) true)
  rw [raw,iid_uniformOfFintype]
  change ((uniformOfFintype (Fin (k*n) → Bool)).map List.ofFn).map _ = _
  rw [PMF.map_comp]
  have h : (decode k n ∘ List.ofFn) = ⇑(blocks k n) := by
    funext a i j
    simp [decode,Function.comp_def,blocks]
  rw [h,uniformOfFintype_map_equiv]

theorem cost (k n : ℕ) : (machine k n).cost = k*n+31 := by
  change k*n+1 + 6 * Nat.card Unit * 3^0 * 3^0 * (4+4*0+4*0+Nat.size 0+Nat.size (Nat.card Unit)) = _
  rw [show Nat.size 0 = 0 by decide,show Nat.card Unit = 1 by simp,show Nat.size 1 = 1 by decide]; omega

theorem probability (n t : ℕ) (H : (Fin n → Bool) → Fin t → Bool) (hM : 100*2^t ≤ 2^n) :
    let k := samples (2^t)
    1/2 ≤ prob ((machine k n).run (unary (k*n))) (fun w => collision H (decode k n w)) := by
  have h := DistinctDigest.probability H (by simpa using hM)
  change (1/2 : ℝ) ≤ prob (iid (uniformOfFintype (Fin n → Bool)) _) _ at h
  have hc : Fintype.card (Fin t → Bool) = 2^t := by simp
  rw [hc] at h
  rw [← law] at h
  unfold prob at h
  rw [PMF.toOuterMeasure_map_apply] at h
  exact h

end Foundations.DistinctDigestSampler
