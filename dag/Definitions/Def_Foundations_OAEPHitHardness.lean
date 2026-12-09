import Definitions.Def_Foundations_OAEPPairHit
/-! The concrete transcript extractors imply negligible hit probabilities
for polynomial native clients under the original TDF hardness premises.
The nonuniform choices are query indices only. -/
namespace Foundations.OAEPHitHardness
open SigabaNeo Cslib ROM OAEPGuardedGame MerkleBounds
open scoped NNReal
theorem eventually_poly {f : ℕ → ℕ} (h : poly f) : PolynomiallyBounded f := by
  obtain ⟨K,d,b⟩ := h
  refine ⟨2*d+1,Filter.eventually_atTop.mpr ⟨max 2 K,?_⟩⟩
  intro n hn
  have two : 2≤n := (le_max_left ..).trans hn
  have hk : K≤n := (le_max_right ..).trans hn
  have sq : n+1≤n^2 := by nlinarith
  calc f n ≤ K*(n+1)^d := b n
       _ ≤ n*(n^2)^d := Nat.mul_le_mul hk (Nat.pow_le_pow_left sq d)
       _ = _ := by change _ = n^(2*d+1);rw [←pow_mul,pow_succ,Nat.mul_comm]

theorem guarded (f : ℕ → Format) (D : ℕ → Trapdoor) (A : ℕ → Machine 1)
    (widths : poly (fun n => (f n).h+(f n).z)) (clock : poly (fun n => (A n).cost))
    (hard : partialHard f D) :
    let p := fun n => OAEPMaskingROM.params (f n).h (f n).z
    let target := fun n (t : TDF.Instance) => true::t.x.drop (8+(f n).h)
    Crypto.Negligible (fun n => Real.toNNReal (prob
      (OAEPTargetHit.joint (p n) (OAEPTargetHit.inputs (D n) (target n)) (A n)) (fun z => z.1∈z.2))) := by
  intro p target
  choose j bounded hit using (fun n => OAEPTargetHit.guarded (f n) (D n) (A n))
  let B := fun n => OAEPCacheAddress.solver (p n) (A n) (j n) 1
  obtain ⟨K,d,bc⟩ := OAEPCacheAddress.uniform
  have wx : Poly id (fun n => max (f n).h (f n).z) := (show Poly id _ from widths).of_le
    (fun n => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))
  have size : Poly id (fun n => 1+(p n).maxInput+(p n).outLen+(A n).cost+1) :=
    (((((MerkleBounds.const 1).add (wx.add (MerkleBounds.const 1))).add wx).add clock).add (MerkleBounds.const 1))
  have polyB : poly (fun n => (B n).cost) :=
    ((MerkleBounds.const K).mul (size.pow d)).of_le (fun n => bc _ _ _ _ (bounded n))
  have T : Poly id (fun n => (A n).time) := (show Poly id _ from clock).of_le (fun n => Nat.le_add_right ..)
  apply Crypto.negligible_of_le ((hard B polyB).polynomiallyBounded_mul (eventually_poly T))
  intro n
  have h := Real.toNNReal_mono (hit n)
  simpa only [Real.toNNReal_mul (Nat.cast_nonneg _),Real.toNNReal_natCast,B,p,target] using h

theorem plus (p : ℕ → ROM.Params) (D : ℕ → Trapdoor) (A : ℕ → Machine 1)
    (widths : poly (fun n => (p n).maxInput+(p n).outLen)) (clock : poly (fun n => (A n).cost))
    (hard : ∀ B : ℕ → Machine,poly (fun n => (B n).cost) → Crypto.Negligible
      (fun n => Real.toNNReal (TDF.owAdv (D n).t (D n).impl (B n)))) :
    Crypto.Negligible (fun n => Real.toNNReal (prob (OAEPPairHit.game (p n) (D n) (A n))
      (fun z => OAEPPairHit.represented z.1 z.2))) := by
  choose i hi j hj hit using (fun n => OAEPPairHit.extract (p n) (D n) (A n))
  let B := fun n => OAEPPairHit.solver (p n) (A n) (i n) (j n)
  obtain ⟨K,d,bc⟩ := OAEPPairHit.cost
  have size : Poly id (fun n => 1+(p n).maxInput+(p n).outLen+(A n).cost) := by
    simpa only [Nat.add_assoc] using (((MerkleBounds.const 1).add (show Poly id _ from widths)).add clock)
  have polyB : poly (fun n => (B n).cost) :=
    ((MerkleBounds.const K).mul (size.pow d)).of_le (fun n => bc _ _ _ _ (hi n) (hj n))
  have T : Poly id (fun n => (A n).time) := (show Poly id _ from clock).of_le (fun n => Nat.le_add_right ..)
  apply Crypto.negligible_of_le ((hard B polyB).polynomiallyBounded_mul (eventually_poly ((T.add (MerkleBounds.const 1)).pow 2)))
  intro n
  have h := Real.toNNReal_mono (hit n)
  simpa only [←Nat.cast_pow,Real.toNNReal_mul (Nat.cast_nonneg _),Real.toNNReal_natCast,B] using h
end Foundations.OAEPHitHardness
