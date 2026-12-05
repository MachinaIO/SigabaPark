import Definitions.Def_Foundations_ProximityMaskVector

open Foundations SigabaNeo Cslib Probability.PMF Foundations.PRFOutputBlocks Foundations.ProximityComparison

theorem solution (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig)
    (P t : ℕ) [Fact P.Prime] (e : Fin t ↪ (Fin p.inLen → Bool))
    (hf : PRF.WellFormed p I) (hs : PRF.Secure p I)
    (hbits : 2^s*Reduction.factor s p t e ≤ 2^p.secBits)
    (hP : P*P ≤ 2^(params s p 1).outLen) (A : Machine) :
    let Q := params s p t
    let q := params s p 1
    let M := Vector.converter Q q P t
    let g := Generator.impl s p I t e
    let U := uniformOfFintype (Fin t → ZMod (P*P))
    |A.acceptProb ((PRG.realInstance Q g).bind M.run) - A.acceptProb (U.map (Vector.digits q P))| ≤
      Real.sqrt ((500000*(Vector.bound Q q P t : ℝ)*A.cost)/2^s) + t*Mask.error P q.outLen := by
  let Q := params s p t
  let q := params s p 1
  let M := Vector.converter Q q P t
  let g := Generator.impl s p I t e
  have h := Reduction.secure s p I t e hf hs hbits (M.andThenLin A)
  unfold IndistBits at h
  rw [Machine.acceptProb_andThenLin,Machine.acceptProb_andThenLin] at h
  have hc : (M.andThenLin A).cost ≤ 500000*Vector.bound Q q P t*A.cost :=
    (Machine.cost_andThenLin_le_mul ..).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Vector.cost ..)))
  let R := A.acceptProb ((PRG.realInstance Q g).bind M.run)
  let J := A.acceptProb ((PRG.idealInstance Q).bind M.run)
  have hb : (R-J)^2 ≤ (500000*(Vector.bound Q q P t : ℝ)*A.cost)/2^s := by
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_comm]
    exact h.trans (by exact_mod_cast hc)
  have hh := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_sq_eq_abs] at hh
  let U := uniformOfFintype (Fin t → ZMod (P*P))
  have hi : |J-A.acceptProb (U.map (Vector.digits q P))| ≤ t*Mask.error P q.outLen := by
    dsimp only [J,M]
    rw [Vector.ideal _ _ _ _ hP (by simp [Q,q,params])]
    exact (FiniteDist.machine_bound _ U _ A).trans (Vector.residue_distance ..)
  exact (abs_sub_le R J _).trans (add_le_add hh hi)
