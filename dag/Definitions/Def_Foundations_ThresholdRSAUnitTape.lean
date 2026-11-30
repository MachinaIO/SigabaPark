import Definitions.Def_Foundations_AccumulatorSignedPower
import Definitions.Def_Foundations_PrimeShamirReplicatedTape
import Definitions.Def_Foundations_ThresholdRSAThree

/-! Exercise 22.9. Signed RSA exponent shares and the two-of-three combiner
on units. The combiner takes the four ordinary share components as input and
computes the selected quotient by extended Euclid, without secret factors. -/
namespace Foundations.ThresholdRSAUnitTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo RSAHashWires
variable {n : ℕ} [NeZero n]

def word (W : ℕ) (x : (ZMod n)ˣ) := toBits W (x : ZMod n).val

private theorem coefficient_inverse (t : ℕ) (a : (ZMod n)ˣ) (h1 : 1<n) (ht : t*(a:ZMod n).val%n=1) : (t : ZMod n) = (↑(a⁻¹) : ZMod n) := by
  have eq : t*(a:ZMod n).val ≡ 1 [MOD n] := ht.trans (Nat.mod_eq_of_lt h1).symm
  have hm : (t : ZMod n)*(a:ZMod n)=1 := by simpa using (ZMod.natCast_eq_natCast_iff ..).mpr eq
  calc _ = (t : ZMod n)*(a:ZMod n)*↑(a⁻¹) := by simp [mul_assoc]
       _ = _ := by rw [hm,one_mul]

private theorem signedValue (t : ℕ) (a b : (ZMod n)ˣ) (z : ℤ)
    (hi : (t : ZMod n)=(↑(a⁻¹) : ZMod n)) :
    (((b:ZMod n).val*(if decide (z<0) then t else (a:ZMod n).val)^z.natAbs : ℕ) : ZMod n) =
      ((b*a^z : (ZMod n)ˣ) : ZMod n) := by
  cases z with
  | ofNat k => simp
  | negSucc k => simp [hi,zpow_negSucc,← inv_pow]

theorem signed (L E : ℕ) (hn : n<2^L) (h1 : 1<n) (a b : (ZMod n)ˣ) (z : ℤ) (hz : z.natAbs<2^E) :
    (AccumulatorSignedPower.machine L E).run
      (AccumulatorSignedPower.input L E n (b:ZMod n).val (a:ZMod n).val z.natAbs (decide (z<0))) =
      PMF.pure (encodeTuple [word L (b*a^z)]) := by
  let av := (a:ZMod n).val
  let bv := (b:ZMod n).val
  let t := val (BezoutInverseMachine.coefficient L av n)
  have hcop := ZMod.val_coe_unit_coprime a
  have hE := RSATDF.InvModP.run_invProg L av n ((ZMod.val_lt _).trans hn) hn h1
  have ht : t*av%n=1 := (hE.2 hcop).2
  have hi := coefficient_inverse t a h1 ht
  rw [AccumulatorSignedPower.run_machine _ _ _ _ _ _ _ hn h1 (ZMod.val_lt _) (ZMod.val_lt _) hcop hz]
  let base := if decide (z<0) then t else av
  have eq := signedValue t a b z hi
  have num := congrArg ZMod.val eq
  rw [ZMod.val_natCast] at num
  change PMF.pure (encodeTuple [toBits L (bv*base^z.natAbs%n)])=_
  rw [num]; rfl

def selected (i j : Fin 3) : ℕ × ℕ :=
  if i=1 then (2,0) else if j=1 then (0,2) else if i=2 then (3,1) else (1,3)

def quotientExpr (w n : ℕ) (u v : ℕ) :=
  let a := Expr.reg v
  let b := Expr.reg u
  let m := Expr.literal (toBits w n)
  Expr.cat (.framed (.cat a m)) (tuple [.literal [true],a,m,b,.literal [true]])

def inputSize (w : ℕ) := 4*(2*w+1)
noncomputable def router (w n : ℕ) (i j : Fin 3) :=
  RSAHashWires.machine (inputSize w) (wires (inputSize w) [w,w,w,w] (quotientExpr w n (selected i j).1 (selected i j).2))
noncomputable def combine (w n : ℕ) (i j : Fin 3) :=
  (router w n i j).andThenLin (AccumulatorSignedPower.machine w 1)

def input (w : ℕ) (x y : (ZMod n)ˣ × (ZMod n)ˣ) := encodeTuple [word w x.1,word w x.2,word w y.1,word w y.2]

theorem combine_law {w : ℕ} (hn : n<2^w) (h1 : 1<n) (i j : Fin 3) (x y : (ZMod n)ˣ × (ZMod n)ˣ) :
    (combine w n i j).run (input w x y) = PMF.pure (encodeTuple [word w (ThresholdRSAThree.combine i j x y)]) := by
  let ws := [word w x.1,word w x.2,word w y.1,word w y.2]
  have hl : (input w x y).length=inputSize w := by simp [input,inputSize,word,encodeTuple_cons,encodeTuple_nil,length_frame]; omega
  have hu : unpack false [w,w,w,w] (input w x y)=ws := by simpa [input,ws,word] using unpack_encode ws
  rw [combine,Machine.run_andThenLin,router,routing _ _ _ _ hl,hu,PMF.pure_bind]
  have each (a b : (ZMod n)ˣ) := signed w 1 hn h1 a b (-1) (by decide)
  have hone : toBits 1 1=[true] := by decide
  by_cases hi : i=1
  · simpa [ws,quotientExpr,selected,hi,eval,frame_id,AccumulatorSignedPower.input,AccumulatorSignedPower.rest,
      word,ThresholdRSAThree.combine,div_eq_mul_inv,hone] using each x.1 y.1
  by_cases hj : j=1
  · simpa [ws,quotientExpr,selected,hi,hj,eval,frame_id,AccumulatorSignedPower.input,AccumulatorSignedPower.rest,
      word,ThresholdRSAThree.combine,div_eq_mul_inv,hone] using each y.1 x.1
  by_cases h2 : i=2
  · simpa [ws,quotientExpr,selected,hi,hj,h2,eval,frame_id,AccumulatorSignedPower.input,AccumulatorSignedPower.rest,
      word,ThresholdRSAThree.combine,div_eq_mul_inv,hone] using each x.2 y.2
  · simpa [ws,quotientExpr,selected,hi,hj,h2,eval,frame_id,AccumulatorSignedPower.input,AccumulatorSignedPower.rest,
      word,ThresholdRSAThree.combine,div_eq_mul_inv,hone] using each y.2 x.2

def budget (w : ℕ) := 500000 * (100000000000000 * (20*(w+1))^4) * AccumulatorSignedPower.bound w 1

theorem cost (w n : ℕ) (i j : Fin 3) : (combine w n i j).cost≤budget w := by
  let u := (selected i j).1
  let v := (selected i j).2
  have hu : u<4 := by unfold u; fin_cases i <;> fin_cases j <;> decide
  have hv : v<4 := by unfold v; fin_cases i <;> fin_cases j <;> decide
  have wid (k : ℕ) (hk : k<4) : ([w,w,w,w][k]?).getD 0=w := by interval_cases k <;> rfl
  have hl : width (inputSize w) [w,w,w,w] (quotientExpr w n u v) ≤ 20*(w+1) := by
    simp only [quotientExpr,tuple,width,wid _ hu,wid _ hv,length_toBits,List.length_cons,List.length_nil]; omega
  have hr := RSAHashWires.cost (inputSize w) (wires (inputSize w) [w,w,w,w] (quotientExpr w n u v)) (20*(w+1))
    (by rw [wires_len]; exact hl)
  have hb := PrimeShamirReplicatedTape.route_bound (20*(w+1)) (inputSize w) (20*(w+1)) (by omega)
    (by unfold inputSize; omega) le_rfl
  exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hr.trans hb)) (AccumulatorSignedPower.cost ..))

end Foundations.ThresholdRSAUnitTape
