import Definitions.Def_Foundations_ShamirRoutes

/-! # Shamir's trick with runtime exponents and modulus (Theorem 10.6, p. 416)
The inverse and exact-division routines recover two Bézout coefficients.
The signs of the two exponents select the group elements or their inverses.
All costs include the program description and the worst-case clock.
-/
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace Foundations.ShamirRoot
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoutes

structure Stage where
  M : Machine
  bound : ℕ
  cost : M.cost ≤ bound

noncomputable def seq (a b : Stage) : Stage :=
  ⟨a.M.andThenLin b.M,500000*a.bound*b.bound,
    (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ a.cost) b.cost)⟩

noncomputable def first (N : ℕ) (a : Stage) : Stage :=
  ⟨Carry.onFirst a.M N,Carry.onFirstFactor N*a.bound,
    (Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ a.cost)⟩

theorem followed (a b : Stage) (x z : List Bool) (ha : a.M.run x = PMF.pure z) :
    (seq a b).M.run x = b.M.run z := by simp [seq,Machine.run_andThenLin,ha]

theorem carried (N : ℕ) (a : Stage) (x z : List Bool) (tail : List (List Bool))
    (hl : (encodeTuple (x::tail)).length ≤ N) (ha : a.M.run x = PMF.pure z) :
    (first N a).M.run (encodeTuple (x::tail)) = PMF.pure (encodeTuple (z::tail)) := by
  rw [first,SchnorrM.SchnorrImpl.frame_append x tail,Carry.run_onFirst _ _ _ _ (by
    simpa [SchnorrM.SchnorrImpl.frame_append] using hl),ha,PMF.pure_map,SchnorrM.SchnorrImpl.frame_append z tail]

noncomputable def unbox (W : ℕ) : Stage :=
  ⟨AccumulatorBinding.unbox W,AccumulatorBinding.unboxBound W,AccumulatorBinding.unbox_cost W⟩
noncomputable def inverse (W : ℕ) : Stage :=
  ⟨BezoutInverseMachine.machine W,BezoutInverseMachine.bound W,BezoutInverseMachine.cost W⟩
noncomputable def product (W : ℕ) : Stage :=
  seq ⟨AccumulatorPower.machine (2*W+1) 1,RSATDF.FSI.costF*((2*W+1)+1+1)^4,
      AccumulatorPower.cost ..⟩ (unbox (2*W+1))
noncomputable def quotient (W : ℕ) : Stage :=
  ⟨ShamirQuotient.machine (2*W+1),ShamirQuotient.bound (2*W+1),ShamirQuotient.cost ..⟩
noncomputable def signed (L E : ℕ) : Stage :=
  ⟨AccumulatorSignedPower.machine L E,AccumulatorSignedPower.bound L E,AccumulatorSignedPower.cost ..⟩
noncomputable def inverseRoute (L W : ℕ) : Stage :=
  ⟨inverseM L W,GGMHM.KM*(200*budget L W+200)^2,inverse_cost L W⟩
noncomputable def inverseStep (L W : ℕ) := seq (inverseRoute L W) (first (budget L W) (inverse W))
noncomputable def productRoute (L W : ℕ) : Stage :=
  ⟨productM L W,GGMHM.KM*(200*budget L W+200)^2,product_cost L W⟩
noncomputable def productStep (L W : ℕ) := seq (productRoute L W) (first (budget L W) (product W))
noncomputable def divideRoute (L W : ℕ) : Stage :=
  ⟨divideM L W,GGMHM.KM*(200*budget L W+200)^2,divide_cost L W⟩
noncomputable def divideStep (L W : ℕ) := seq (divideRoute L W) (first (budget L W) (quotient W))
noncomputable def powerRoute (L W : ℕ) : Stage :=
  ⟨powerM L W,GGMHM.KM*(200*budget L W+200)^2,power_cost L W⟩
noncomputable def powerStep (L W : ℕ) := seq (powerRoute L W) (first (budget L W) (seq (signed L W) (unbox L)))
noncomputable def finishRoute (L W : ℕ) : Stage :=
  ⟨finishM L W,GGMHM.KM*(200*budget L W+200)^2,finish_cost L W⟩
noncomputable def algorithm (L W : ℕ) :=
  seq (inverseStep L W) (seq (productStep L W) (seq (divideStep L W)
    (seq (powerStep L W) (seq (finishRoute L W) (signed L (ShamirQuotient.K (2*W+1)))))))

def signedUnit {n : ℕ} (b : Bool) (a : (ZMod n)ˣ) := if b then a⁻¹ else a

theorem groupPower (L E n : ℕ) [NeZero n] (hn : 1 < n) (hL : n < 2^L)
    (a b : (ZMod n)ˣ) (k : ℕ) (hk : k < 2^E) (neg : Bool) :
    (signed L E).M.run (AccumulatorSignedPower.input L E n (b : ZMod n).val
      (a : ZMod n).val k neg) = PMF.pure (encodeTuple [toBits L
        ((b * signedUnit neg a ^ k : (ZMod n)ˣ) : ZMod n).val]) := by
  let av := (a : ZMod n).val
  have hc := ZMod.val_coe_unit_coprime a
  obtain ⟨t, ht, hw⟩ : ∃ t : ℕ, t * av % n = 1 ∧
      val (BezoutInverseMachine.coefficient L av n) = t :=
    ⟨_, ((RSATDF.InvModP.run_invProg L av n ((ZMod.val_lt _).trans hL) hL hn).2 hc).2, rfl⟩
  have hmul : (t : ZMod n) * (a : ZMod n) = 1 := by
    have he := (ZMod.natCast_eq_natCast_iff (t*av) 1 n).mpr (ht.trans (Nat.mod_eq_of_lt hn).symm)
    simpa only [Nat.cast_mul,Nat.cast_one,show (av : ZMod n) = (a : ZMod n) from ZMod.natCast_zmod_val _] using he
  have hi : (t : ZMod n) = (↑(a⁻¹) : ZMod n) := by
    calc _ = (t : ZMod n)*(a : ZMod n)*↑(a⁻¹) := by simp [mul_assoc]
         _ = _ := by rw [hmul,one_mul]
  rw [signed, AccumulatorSignedPower.run_machine L E n _ _ k neg hL hn (ZMod.val_lt _) (ZMod.val_lt _) hc hk]
  rw [hw]
  apply congrArg (fun z => PMF.pure (encodeTuple [toBits L z]))
  change (b : ZMod n).val*(if neg then t else av)^k%n = _
  have hbase : ((if neg then t else av : ℕ) : ZMod n) = (↑(signedUnit neg a) : ZMod n) := by
    cases neg <;> simp [signedUnit,av,hi]
  calc
    _ = (((((b : ZMod n).val*(if neg then t else av)^k : ℕ) : ZMod n))).val := (ZMod.val_natCast ..).symm
    _ = _ := by simp only [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val,hbase,Units.val_mul,Units.val_pow_eq_pow_val]

def request (L W n e f : ℕ) (w y : (ZMod n)ˣ) (sf se : Bool) :=
  encodeTuple [toBits L n,toBits W e,toBits W f,toBits L (w : ZMod n).val,
    toBits L (y : ZMod n).val,[sf],[se]]

theorem inverse_run' (L W n e f : ℕ) (w y : (ZMod n)ˣ) (sf se : Bool)
    (he : e < 2^W) (hf : f < 2^W) (he1 : 1 < e) (hc : f.Coprime e) :
    ∃ t < 2^W, t*f%e = 1 ∧ (inverseStep L W).M.run (request L W n e f w y sf se) =
      PMF.pure (encodeTuple [toBits W t,toBits L n,toBits W e,toBits W f,toBits L (w : ZMod n).val,
        toBits L (y : ZMod n).val,[sf],[se]]) := by
  let t := val (BezoutInverseMachine.coefficient W f e)
  obtain ⟨hl,ht⟩ := (RSATDF.InvModP.run_invProg W f e hf he he1).2 hc
  change (BezoutInverseMachine.coefficient W f e).length = W at hl
  have hw : BezoutInverseMachine.coefficient W f e = toBits W t :=
    (toBits_val _).symm.trans (congrArg (fun l => toBits l t) hl)
  refine ⟨t,by simpa [t,hl] using val_lt (BezoutInverseMachine.coefficient W f e),ht,?_⟩
  rw [inverseStep,followed _ _ _ _ (inverse_run L W _ _ _ _ _ _ _ (by simp) (by simp) (by simp)
    (by simp) (by simp) rfl rfl)]
  apply carried
  · simp [budget,encodeTuple_cons,encodeTuple_nil]; omega
  · exact (BezoutInverseMachine.run_machine W f e).trans (congrArg PMF.pure hw)

private theorem pad (W x : ℕ) (hx : x < 2^W) :
    toBits W x ++ List.replicate (W+1) false = toBits (2*W+1) x :=
  RSATDF.InvModP.word_eq (by simp; omega) (by rw [RSATDF.InvModP.val_append_rep,RSATDF.InvModP.toBits_lt hx])

theorem product_run' (L W n e f t : ℕ) (w y : (ZMod n)ˣ) (sf se : Bool)
    (hf : f < 2^W) (ht : t < 2^W) :
    (productStep L W).M.run (encodeTuple [toBits W t,toBits L n,toBits W e,toBits W f,
      toBits L (w : ZMod n).val,toBits L (y : ZMod n).val,[sf],[se]]) =
    PMF.pure (encodeTuple [toBits (2*W+1) (t*f),toBits W e,toBits L (w : ZMod n).val,
      toBits L (y : ZMod n).val,toBits L n,toBits W t,[sf],[se]]) := by
  have hT : 2^W ≤ (2:ℕ)^(2*W) := Nat.pow_le_pow_right (by decide) (by omega)
  have htf : t*f < 2^(2*W) := by
    rw [two_mul,pow_add]; exact Nat.mul_lt_mul_of_lt_of_le ht hf.le (by positivity)
  rw [productStep,followed _ _ _ _ (product_run L W _ _ _ _ _ _ _ _ (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp) rfl rfl)]
  unfold productWord
  rw [pad W t ht,pad W f hf]
  apply carried
  · simp [budget,encodeTuple_cons,encodeTuple_nil]; omega
  · have hv := AccumulatorPower.run_machine (2*W+1) 1 (2^(2*W)) t f 1
      (Nat.pow_lt_pow_right (by decide) (by omega)) (ht.trans_le hT) (hf.trans_le hT) (by decide)
    simp only [pow_one,Nat.mod_eq_of_lt htf] at hv
    rw [product,followed _ _ _ _ hv]
    exact AccumulatorBinding.unbox_run .. 

theorem divide_run' (L W n e f t : ℕ) (w y : (ZMod n)ˣ) (sf se : Bool)
    (he : e < 2^W) (he1 : 1 < e) (htf : t*f < 2^(2*W+1)) :
    (divideStep L W).M.run (encodeTuple [toBits (2*W+1) (t*f),toBits W e,toBits L (w : ZMod n).val,
      toBits L (y : ZMod n).val,toBits L n,toBits W t,[sf],[se]]) =
    PMF.pure (encodeTuple [toBits (ShamirQuotient.K (2*W+1)) (t*f/e),toBits L (w : ZMod n).val,
      toBits L (y : ZMod n).val,toBits L n,toBits W t,[sf],[se]]) := by
  rw [divideStep,followed _ _ _ _ (divide_run L W _ _ _ _ _ _ _ _ (by simp) (by simp)
     (by simp) (by simp) (by simp) (by simp) rfl rfl)]
  unfold divideWord
  rw [List.append_assoc,pad W e he]
  apply carried
  · simp [budget,encodeTuple_cons,encodeTuple_nil];omega
  · exact ShamirQuotient.run_machine _ _ _ htf
      (he.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)

private theorem input_eq (L E n b a k : ℕ) (neg : Bool) :
    AccumulatorSignedPower.input L E n b a k neg = encodeTuple
      [toBits L a ++ toBits L n,[neg],toBits L a,toBits L n,toBits L b,toBits E k] :=
  (SchnorrM.SchnorrImpl.frame_append _ _).symm

theorem power_run' (L W n t q : ℕ) [NeZero n] (w y : (ZMod n)ˣ) (sf se : Bool)
    (hn : 1 < n) (hL : n < 2^L) (ht : t < 2^W) :
    (powerStep L W).M.run (encodeTuple [toBits (ShamirQuotient.K (2*W+1)) q,toBits L (w : ZMod n).val,
      toBits L (y : ZMod n).val,toBits L n,toBits W t,[sf],[se]]) =
    PMF.pure (encodeTuple [toBits L ((signedUnit sf w ^ t : (ZMod n)ˣ) : ZMod n).val,
      toBits (ShamirQuotient.K (2*W+1)) q,toBits L (y : ZMod n).val,toBits L n,[se]]) := by
  rw [powerStep,followed _ _ _ _ (power_run L W _ _ _ _ _ _ _ (by simp) (by simp)
    (by simp) (by simp) (by simp) rfl rfl)]
  unfold powerWord
  apply carried
  · simp [budget,ShamirQuotient.K,encodeTuple_cons,encodeTuple_nil];omega
  · have h := groupPower L W n hn hL w 1 t ht sf
    simp only [one_mul,Units.val_one,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn] at h
    rw [input_eq] at h
    rw [followed _ _ _ _ h]
    exact AccumulatorBinding.unbox_run ..

theorem computation (L W n e f : ℕ) [NeZero n] (w y : (ZMod n)ˣ) (sf se : Bool)
    (hn : 1 < n) (hL : n < 2^L) (he : e < 2^W) (hf : f < 2^W) (he1 : 1 < e) (hc : f.Coprime e) :
    ∃ t q : ℕ, t < 2^W ∧ f*t = 1 + e*q ∧
      (algorithm L W).M.run (request L W n e f w y sf se) =
        PMF.pure (encodeTuple [toBits L (((signedUnit sf w ^ t * signedUnit se y ^ q : (ZMod n)ˣ)) : ZMod n).val]) := by
  obtain ⟨t,ht,hmod,hr⟩ := inverse_run' L W n e f w y sf se he hf he1 hc
  let q := t*f/e
  have hft : f*t = 1+e*q := by
    have h := Nat.mod_add_div (t*f) e
    rw [hmod] at h; exact (Nat.mul_comm f t).trans h.symm
  have htf : t*f < 2^(2*W+1) := by
    apply lt_trans _ (Nat.pow_lt_pow_right (a := 2) (by decide) (Nat.lt_succ_self (2*W)))
    rw [two_mul,pow_add];exact Nat.mul_lt_mul_of_lt_of_le ht hf.le (by positivity)
  have hq : q < 2^(ShamirQuotient.K (2*W+1)) :=
    (Nat.div_le_self ..).trans_lt (htf.trans_le (Nat.pow_le_pow_right (by decide)
      (by unfold ShamirQuotient.K; omega)))
  refine ⟨t,q,ht,hft,?_⟩
  rw [algorithm,followed _ _ _ _ hr,followed _ _ _ _ (product_run' L W n e f t w y sf se hf ht),
    followed _ _ _ _ (divide_run' L W n e f t w y sf se he he1 htf),
    followed _ _ _ _ (power_run' L W n t q w y sf se hn hL ht),
    followed _ _ _ _ (finish_run L W _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) rfl)]
  simpa only [input_eq,finishWord] using groupPower L _ n hn hL y (signedUnit sf w ^ t) q hq se

private theorem bezoutPower {G : Type} [CommGroup G] (w y : G) (e f t q : ℕ)
    (hw : w^e = y^f) (ht : f*t = 1+e*q) : (w^t*(y⁻¹)^q)^e = y := by
  rw [mul_pow,←pow_mul w,mul_comm t e,pow_mul,hw,←pow_mul,ht,pow_add,pow_one,
    ←pow_mul,mul_comm q e,inv_pow,mul_assoc,mul_inv_cancel,mul_one]

theorem roots (L W n : ℕ) [NeZero n] (e f : ℤ) (w y : (ZMod n)ˣ)
    (hn : 1 < n) (hL : n < 2^L) (he : e.natAbs < 2^W) (hf : f.natAbs < 2^W)
    (he1 : 1 < e.natAbs) (hc : f.natAbs.Coprime e.natAbs) (hw : w^e = y^f) :
    ∃ x : (ZMod n)ˣ, x^e = y ∧ (algorithm L W).M.run
      (request L W n e.natAbs f.natAbs w y (decide (f < 0)) (decide (0 ≤ e))) =
        PMF.pure (encodeTuple [toBits L (x : ZMod n).val]) := by
  obtain ⟨t,q,_,ht,hr⟩ := computation L W n e.natAbs f.natAbs w y _ _ hn hL he hf he1 hc
  refine ⟨_,?_,hr⟩
  cases e with
  | ofNat e =>
    cases f with
    | ofNat f =>
      have hpos : ¬ ((f : ℤ) < 0) := by omega
      simpa [signedUnit,hpos] using bezoutPower w y e f t q (by simpa using hw) ht
    | negSucc f =>
      simpa [signedUnit] using (show ((w⁻¹)^t*(y⁻¹)^q)^e = y from bezoutPower (w⁻¹) y e (f+1) t q (by
        simpa [zpow_negSucc, inv_pow] using congrArg Inv.inv hw) ht)
  | negSucc e =>
    cases f with
    | ofNat f =>
      have h := bezoutPower w (y⁻¹) (e+1) f t q (by
        simpa [zpow_negSucc,inv_pow] using congrArg Inv.inv hw) ht
      simpa [signedUnit,zpow_negSucc,show ¬ ((f : ℤ) < 0) by omega] using congrArg Inv.inv h
    | negSucc f =>
      have h := bezoutPower (w⁻¹) (y⁻¹) (e+1) (f+1) t q (by
        simpa [zpow_negSucc,inv_pow] using hw) ht
      simpa [signedUnit,zpow_negSucc] using congrArg Inv.inv h

end Foundations.ShamirRoot
