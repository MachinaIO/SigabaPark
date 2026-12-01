import Definitions.Def_Foundations_ThresholdSpanEliminate
import Definitions.Def_Foundations_CurveField
import Mathlib.FieldTheory.Finite.Basic

/-! Modular row elimination on a clocked tape. A work item contains the
pivot denominator, the lower row's pivot entry, and both entries of one
column. The four arithmetic instructions are independent of matrix size. -/
namespace Foundations.ThresholdSpanPivotTape
open SigabaNeo Cslib CurveField ShamirRoot RSAHashStages
variable {q : ℕ} [Fact q.Prime]

def ops : List Instr := [⟨Op.fermat,.r 0,.r 0⟩,⟨Op.times,.r 0,.r 2⟩,
  ⟨Op.times,.r 0,.r 4⟩,⟨Op.minus,.r 6,.r 0⟩]
noncomputable def cell (q : ℕ) := ShamirRoot.seq (compile q ops 4) (route (sizes q 8) (.reg 0))
def arg (v a p s : ZMod q) := encodeTuple (fields q [v.val,a.val,p.val,s.val])

theorem run (v a p s : ZMod q) (hn : v≠0) : (cell q).M.run (arg v a p s)=PMF.pure (word q (s-(a/v)*p).val) := by
  have hp := Fact.out (p:=q.Prime)
  let data := [v.val,a.val,p.val,s.val]
  let out := execute q ops data
  have valid : Valid ops data.length := by simp [ops,Valid,Instr.OK,Arg.OK,data]
  have rs := law q hp.one_lt ops data valid (by simp [data,v.val_lt,a.val_lt,p.val_lt,s.val_lt])
  have len : out.length=8 := rfl
  change (compile q ops data.length).M.run (encodeTuple (fields q data))=PMF.pure (encodeTuple (fields q out)) at rs
  change (seq (compile q ops data.length) (route (sizes q 8) (.reg 0))).M.run (encodeTuple (fields q data))=_
  rw [followed _ _ _ _ rs,route_run _ _ _ (by rw [lens,len])]
  let inv := DLog.ECParams.invm q v.val
  let coeff := inv*a.val%q
  let prod := coeff*p.val%q
  let z := DLog.ECParams.subm q s.val prod
  change PMF.pure (word q z)=_
  have hi : (inv : ZMod q)=v⁻¹ := by
    change ((DLog.ECParams.invm q v.val : ℕ) : ZMod q)=v⁻¹
    rw [DLog.ECParams.invm,DLog.powMod_eq]
    rw [ZMod.natCast_mod,Nat.cast_pow,ZMod.natCast_zmod_val]
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ,show q-2+1=q-1 by have := hp.two_le;omega];exact ZMod.pow_card_sub_one_eq_one hn
  have hc : (coeff : ZMod q)=a/v := by simp [coeff,hi,div_eq_mul_inv,mul_comm]
  have hm : (prod : ZMod q)=(a/v)*p := by simp [prod,hc]
  have hmod : z<q := Nat.mod_lt _ hp.pos
  have hpr : prod<q := Nat.mod_lt _ hp.pos
  have val : (z : ZMod q)=s-(a/v)*p := by
    dsimp [z,DLog.ECParams.subm]
    rw [Nat.mod_eq_of_lt s.val_lt,Nat.mod_eq_of_lt hpr,ZMod.natCast_mod,Nat.cast_sub (by omega),Nat.cast_add,
      ZMod.natCast_self,ZMod.natCast_zmod_val,add_zero,hm]
  rw [←val,ZMod.val_natCast,Nat.mod_eq_of_lt hmod]

theorem row {n : ℕ} (r s : ThresholdSpanEliminate.Row (ZMod q) n) (j l : Fin n) (hn : r.1 j≠0) :
    (cell q).M.run (arg (r.1 j) (s.1 j) (r.1 l) (s.1 l))=
      PMF.pure (word q ((ThresholdSpanEliminate.reduce r j s).1 l).val) := by
  simpa [ThresholdSpanEliminate.reduce] using run (r.1 j) (s.1 j) (r.1 l) (s.1 l) hn

end Foundations.ThresholdSpanPivotTape
