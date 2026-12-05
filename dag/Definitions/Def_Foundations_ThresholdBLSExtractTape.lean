import Definitions.Def_Foundations_ThresholdBLSSelectedSum
import Definitions.Def_Foundations_ThresholdBLSRowTape
import Definitions.Def_Foundations_ThresholdBLSAccountable

/-! Clocked extraction of the victim's signature using a runtime signer mask,
the encoded aggregate, the ordinary hash and the known non-victim keys. -/
namespace Foundations.ThresholdBLSExtractTape
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Pairing
open ThresholdBLSLinear ThresholdBLSRowTape RSAHashWires RSAHashStages ShamirRoot
variable (P : Certified.Params) {N : ℕ}
abbrev w := AdditivePad.width P.val.q
def widths (N : ℕ) := [N*w P,N,g1Width P,g1Width P]
def input (other : Fin N → F P) (mask : Fin N → Bool) (hash agg : W) :=
  encodeTuple [SubsetSumVerifyTape.weights (w P) other,List.ofFn mask,hash,agg]

noncomputable def sumStage (N : ℕ) :=
  let m := ThresholdBLSSelectedSum.machine (w P) N P.val.q
  save (widths P N) (.cat (.reg 0) (.reg 1)) ⟨m,m.cost,le_rfl⟩
noncomputable def negative (N : ℕ) :=
  let m := AdditivePad.machine P.val.q true
  save (w P :: widths P N) (.cat (.reg 0) (.literal (AdditivePad.word P.val.q 0))) ⟨m,m.cost,le_rfl⟩
noncomputable def machine (N : ℕ) := ShamirRoot.seq (sumStage P N) (ShamirRoot.seq (negative P N)
  (ShamirRoot.seq (route (w P :: w P :: widths P N) (tuple [.take (k P) (.reg 0),.reg 4,.reg 5]))
    (CurveScalar.machine P.val.curve P.val.q.log2)))

theorem neg (a : F P) : (AdditivePad.machine P.val.q true).run
    (AdditivePad.word P.val.q a.val ++ AdditivePad.word P.val.q 0)=PMF.pure (AdditivePad.word P.val.q (-a).val) := by
  have hq : 0<P.val.q := (Fact.out : P.val.q.Prime).pos
  rw [AdditivePad.run_machine _ hq _ _ _ (ZMod.val_lt a) hq]
  have eq : ((a.val*(P.val.q-1) : ℕ) : F P) = -a := by
    simp [Nat.cast_sub (show 1≤P.val.q by omega),ZMod.natCast_zmod_val]
  have ev := congrArg ZMod.val eq
  rw [ZMod.val_natCast] at ev
  simp [AdditivePad.multiplier,ev]

theorem run (other : Fin N → F P) (mask : Fin N → Bool) (h y : F P) :
    (machine P N).M.run (input P other mask (encode P h) (encode P y))=
      PMF.pure (encode P (y+(-(BitString.SubsetSum.hash other mask))*h)) := by
  let ws := [SubsetSumVerifyTape.weights (w P) other,List.ofFn mask,encode P h,encode P y]
  let z := BitString.SubsetSum.hash other mask
  have len : ws.map List.length=widths P N := by
    simp [ws,widths,SubsetSumVerifyTape.weights,List.length_flatten,Function.comp_def,g1_len]
  have cap : 2*P.val.q≤2^(w P) := by
    change 2*P.val.q≤2^(P.val.q.size+1)
    rw [pow_succ]
    have := Nat.lt_size_self P.val.q
    omega
  have add := ThresholdBLSSelectedSum.sum (w P) N P.val.q cap other mask
  let pos := AdditivePad.word P.val.q z.val
  let negw := AdditivePad.word P.val.q (-z).val
  have first : (sumStage P N).M.run (encodeTuple ws)=PMF.pure (encodeTuple (pos::ws)) := by
    apply save_run _ _ _ _ _ len
    exact add
  have wide : (AdditivePad.word P.val.q z.val).length=w P := length_toBits ..
  have lpos : (pos::ws).map List.length=w P :: widths P N := by simp [pos,wide,len]
  have second : (negative P N).M.run (encodeTuple (pos::ws))=PMF.pure (encodeTuple (negw::pos::ws)) := by
    apply save_run _ _ _ _ _ lpos
    simpa [eval,pos] using neg P z
  have lneg : (negw::pos::ws).map List.length=w P :: w P :: widths P N := by simp [negw,AdditivePad.word,lpos]
  have small : k P≤w P := by
    unfold k w AdditivePad.width
    have hpos : P.val.q≠0 := (Fact.out : P.val.q.Prime).ne_zero
    have less : P.val.q.log2<P.val.q.size := by
      exact (Nat.log2_lt hpos).2 (Nat.lt_size_self _)
    omega
  change (machine P N).M.run (encodeTuple ws)=_
  rw [machine,followed _ _ _ _ first,followed _ _ _ _ second,followed _ _ _ _ (route_run _ _ _ lneg)]
  simpa [ws,eval_tuple,eval,negw,AdditivePad.word,bits,ModArith.take_toBits _ _ _ small,z] using g1_step P (-z) h y

end Foundations.ThresholdBLSExtractTape
