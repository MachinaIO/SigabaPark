import Definitions.Def_Foundations_GQExtractCost
import Definitions.Def_Foundations_HomSigmaTape
/-! # Binary signed inverse of a difference of Sigma challenges
The public order is compiled into a literal. A comparison, subtraction and
extended Euclidean loop compute a signed inverse modulo that order. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace Foundations.HomScalarMachine
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo ShamirRoot RSAHashStages RSAHashWires RSAHashUnitBranch
def pairArg (swap : Bool) := tuple [.reg 0,.reg (if swap then 2 else 1),.reg (if swap then 1 else 2)]
noncomputable def sort (h : ℕ) := seq (save [h,h] (.cat (.reg 0) (.reg 1)) (diff true h))
  (branch (bytes [1,h,h]) (route [1,h,h] (pairArg true)) (route [1,h,h] (pairArg false)))
def invArg (h m : ℕ) : Expr := .cat (.reg 0) (.cat (.literal (List.replicate m.size false)) (.literal (toBits (h+m.size) m)))
noncomputable def program (h m : ℕ) := seq (sort h)
  (seq (save [1,h,h] (.cat (.reg 1) (.reg 2)) (diff false h))
    (seq (save [h,1,h,h] (invArg h m) (inverse (h+m.size)))
      (route [h+m.size,h,1,h,h] (tuple [.reg 2,.reg 0]))))
theorem sorted (h a b : ℕ) (pos : 0<h) (ha : a<2^h) (hb : b<2^h) :
    (sort h).M.run (encodeTuple [toBits h a,toBits h b])=
      PMF.pure (encodeTuple [[decide (a<b)],toBits h (max a b),toBits h (min a b)]) := by
  let ws := [toBits h a,toBits h b]
  have cmp : (save [h,h] (.cat (.reg 0) (.reg 1)) (diff true h)).M.run (encodeTuple ws)=
      PMF.pure (encodeTuple ([decide (a<b)]::ws)) := by
    apply save_run _ _ _ _ _ (by simp [ws])
    exact RSAHashDifference.run_machine true h a b pos ha hb (by intro e;contradiction)
  rw [sort,followed _ _ _ _ cmp]
  let xs := [decide (a<b)]::ws
  have len : xs.map List.length=[1,h,h] := by simp [xs,ws]
  rw [branch_run _ _ _ _ (by rw [enc_len,len]),RSAHashSort.bit_tuple]
  by_cases e : a<b
  · rw [if_pos (decide_eq_true e),route_run _ _ xs len,max_eq_right e.le,min_eq_left e.le]
    rfl
  · rw [if_neg (by simp [e]),route_run _ _ xs len,max_eq_left (by omega),min_eq_right (by omega)]
    rfl
private theorem inv_run (w d m : ℕ) : (inverse w).M.run (toBits w d++toBits w m)=
    PMF.pure (BezoutInverseMachine.coefficient w d m) := BezoutInverseMachine.run_machine .. 
private theorem inv_spec (w d m : ℕ) (hd : d<2^w) (hm : m<2^w) (pos : 1<m) (cop : d.Coprime m) :
    let bits := BezoutInverseMachine.coefficient w d m
    bits.length=w ∧ val bits*d%m=1 := (RSATDF.InvModP.run_invProg w d m hd hm pos).2 cop
attribute [local irreducible] BezoutInverseMachine.coefficient ShamirRoot.inverse RSAHashStages.route RSAHashStages.save
theorem ordered (h m hi lo : ℕ) (neg : Bool) (pos : 0<h) (hm : 1<m)
    (large : hi<2^h) (lt : lo<hi) (cop : (hi-lo).Coprime m) :
    let w := h+m.size
    let bits := BezoutInverseMachine.coefficient w (hi-lo) m
    bits.length=w ∧ val bits*(hi-lo)%m=1 ∧
      ((seq (save [1,h,h] (.cat (.reg 1) (.reg 2)) (diff false h))
        (seq (save [h,1,h,h] (invArg h m) (inverse w))
          (route [w,h,1,h,h] (tuple [.reg 2,.reg 0])))).M.run (encodeTuple [[neg],toBits h hi,toBits h lo])=
        PMF.pure (encodeTuple [[neg],bits])) := by
  intro w bits
  let d := hi-lo
  let ws := [[neg],toBits h hi,toBits h lo]
  have small : d<2^h := (Nat.sub_le ..).trans_lt large
  have ext : d<2^w := small.trans_le (Nat.pow_le_pow_right (by decide) (by unfold w;omega))
  have modFit : m<2^w := (Nat.lt_size_self m).trans_le (Nat.pow_le_pow_right (by decide) (by unfold w;omega))
  obtain ⟨len,modEq⟩ := inv_spec w d m ext modFit hm cop
  change bits.length=w at len
  refine ⟨len,modEq,?_⟩
  have sub : (save [1,h,h] (.cat (.reg 1) (.reg 2)) (diff false h)).M.run (encodeTuple ws)=
      PMF.pure (encodeTuple (toBits h d::ws)) := by
    apply save_run _ _ _ _ _ (by simp [ws])
    simpa only [diff,ws,eval,d,if_false,Bool.false_eq_true,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] using RSAHashDifference.run_machine false h hi lo pos large (lt.trans large) (by intro;omega)
  have pad : toBits h d++List.replicate m.size false=toBits w d :=
    RSATDF.InvModP.word_eq (by simp [w]) (by rw [RSATDF.InvModP.val_append_rep,ModArith.toBits_lt_val small])
  have inv : (save [h,1,h,h] (invArg h m) (inverse w)).M.run (encodeTuple (toBits h d::ws))=
      PMF.pure (encodeTuple (bits::toBits h d::ws)) := by
    apply save_run _ _ _ _ _ (by simp [ws])
    simp only [invArg,eval,List.map_id,List.getElem?_cons_zero,Option.getD_some]
    rw [←List.append_assoc,pad]
    exact inv_run w d m
  rw [followed _ _ _ _ sub,followed _ _ _ _ inv,route_run _ _ (bits::toBits h d::ws) (by simp [len,ws])]
  rfl
theorem law (h m a b : ℕ) (pos : 0<h) (hm : 1<m) (ha : a<2^h) (hb : b<2^h) (ne : a≠b)
    (cop : (max a b-min a b).Coprime m) :
    let d := max a b-min a b
    let bits := BezoutInverseMachine.coefficient (h+m.size) d m
    bits.length=h+m.size ∧ val bits*d%m=1 ∧ (program h m).M.run (encodeTuple [toBits h a,toBits h b])=
      PMF.pure (encodeTuple [[decide (a<b)],bits]) := by
  have lt : min a b<max a b := by omega
  obtain ⟨x,y,run⟩ := ordered h m (max a b) (min a b) (decide (a<b)) pos hm (by omega) lt cop
  exact ⟨x,y,followed _ _ _ _ (sorted h a b pos ha hb) |>.trans run⟩
end Foundations.HomScalarMachine
