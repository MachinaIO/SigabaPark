import Definitions.Def_Foundations_SubsetSumCoinTape

/-! # Precision and cost of scalar draws for encoded Sigma protocols

A public modulus is built into the fixed-tape program. The modulus width and
precision enter the clock polynomial; neither the number of field elements
nor the size of the protocol transcript enters its description as a table.
The error bound survives any common continuation, including randomized ones. -/
namespace Foundations.SigmaScalarDraw
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Cslib.Probability.PMF
variable (q t : ℕ) [NeZero q]
def width := q.size+1
noncomputable def machine := SubsetSumCoinTape.machine (width q) q t
noncomputable def residue := (uniformOfFintype (Fin (2^t))).map (fun u => (u.val : ZMod q))

theorem width_ok : 2*q ≤ 2^(width q) := by
  have h := Nat.lt_size_self q; simp [width,pow_succ]; omega

theorem law : (machine q t).run [] = (residue q t).map (fun z => toBits (width q) z.val) := by
  rw [machine,SubsetSumCoinTape.raw _ _ _ (width_ok q)]
  change (BitString.uniformList t).map ((fun i => toBits (width q) (i%q)) ∘ val) = _
  rw [← PMF.map_comp,DHM.map_val_uniformList]
  simp [residue,PMF.map_comp,Function.comp_def,ZMod.val_natCast]

theorem decoded : ((machine q t).run []).map (fun w => (val w : ZMod q)) = residue q t := by
  rw [law,PMF.map_comp]
  convert PMF.map_id (residue q t) using 1
  congr 1; funext z
  have h := width_ok q
  have hz := z.val_lt
  simp [Function.comp_def,ModArith.toBits_lt_val (show z.val < 2^(width q) by omega)]

theorem continuation {Y : Type} [Fintype Y] (next : ZMod q → PMF Y) :
    dist (((machine q t).run []).bind (fun w => next (val w))) ((uniformOfFintype (ZMod q)).bind next)
      ≤ ((2^t % q : ℕ) : ℝ)/(2:ℝ)^t := by
  have e := congrArg (fun P : PMF (ZMod q) => P.bind next) (decoded q t)
  rw [PMF.bind_map] at e
  simp only [Function.comp_def] at e
  rw [e]
  apply (dist_bind_le ..).trans
  simpa [residue] using dist_map_natCast_uniformOfFintype_le (2^t) q

set_option maxRecDepth 10000 in
theorem uniform_cost : ∃ K : ℕ, ∀ q t : ℕ, (machine q t).cost ≤ K*(q.size+t+1)^4 := by
  let c := ModuloChallenge.core.size+700
  refine ⟨4018*7^4 + 846*3^34*c^2,?_⟩
  intro q t
  let X := q.size+t+1
  let A := SubsetSumCoinTape.count (width q) t
  have pos : 1 ≤ X := by unfold X; omega
  have ha : A+2 ≤ 7*X := by simp [A,SubsetSumCoinTape.count,width,X]; omega
  have clock := DHM.clockOf_le (n:=0) (A:=A) (B:=1) (Y:=7*X) (by omega)
  have hs : 60*A+ModuloChallenge.core.size+64 ≤ c*X := by
    have hh := Nat.mul_le_mul_left ModuloChallenge.core.size pos
    dsimp [c]; rw [Nat.add_mul]; omega
  have cost := SubsetSumCoinTape.cost (width q) q t
  apply cost.trans
  change DHM.clockOf 0 A 1 + 846*3^34*(60*A+ModuloChallenge.core.size+64)^2 ≤ _*X^4
  rw [Nat.add_mul]
  apply Nat.add_le_add
  · simpa only [mul_pow, ← Nat.mul_assoc] using clock
  · have hh := Nat.pow_le_pow_left hs 2
    rw [mul_pow] at hh
    have le := Nat.pow_le_pow_right pos (by decide : 2 ≤ 4)
    exact (Nat.mul_le_mul_left (846*3^34) (hh.trans (Nat.mul_le_mul_left (c^2) le))).trans_eq
      (Nat.mul_assoc _ _ _).symm

end Foundations.SigmaScalarDraw
