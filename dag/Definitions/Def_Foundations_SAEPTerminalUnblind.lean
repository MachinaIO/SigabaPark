import Definitions.Def_Foundations_SAEPTerminalRatio
import Definitions.Def_Foundations_CurveRemainder
import Definitions.Def_Foundations_GQExtractCost

/-! Unblind a terminal candidate whose integer numerator can exceed the
runtime modulus. A failed Euclidean recovery returns the empty RSA answer. -/
set_option maxRecDepth 8192
namespace Foundations.SAEPTerminalUnblind
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashStages RSAHashWires ShamirRoot MerkleBounds
def sizes (w d : ℕ) := [1,w,w,d]
def divArg (w d : ℕ) : Expr := .cat (.reg 3) (.cat (.reg 1) (.literal (List.replicate (d-w) false)))
def invArg (w : ℕ) : Expr := tuple [.reg 3,.reg 2,.take w (.reg 0)]
noncomputable def remStage (d : ℕ) : Stage := ⟨CurveRemainder.remainder d,_,CurveRemainder.cost d⟩
noncomputable def invStage (w : ℕ) : Stage := ⟨RSAFDHUnblind.machine w,_,le_rfl⟩
noncomputable def success (w d : ℕ) :=
  ShamirRoot.seq (save (sizes w d) (divArg w d) (remStage d))
    (ShamirRoot.seq (route (ShamirQuotient.K d::sizes w d) (invArg w)) (ShamirRoot.seq (invStage w) (unbox w)))
noncomputable def finish (w d : ℕ) := branch (bytes (sizes w d)) (success w d) (route (sizes w d) (.literal []))

theorem output (w d n X : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^w) (hwd : w≤d)
    (hx : X<2^d) (ok : Bool) (u : (ZMod n)ˣ) :
    (finish w d).M.run (encodeTuple [[ok],toBits w n,toBits w (u:ZMod n).val,toBits d X]) =
      PMF.pure (if ok then toBits w ((↑(u⁻¹):ZMod n)*(X:ZMod n)).val else []) := by
  let ws := [[ok],toBits w n,toBits w (u:ZMod n).val,toBits d X]
  have hl : ws.map List.length=sizes w d := by simp [ws,sizes]
  change (finish w d).M.run (encodeTuple ws)=_
  rw [finish,branch_run _ _ _ _ (by rw [enc_len,hl])]
  have test : hd (encodeTuple ws).tail=ok := by cases ok <;> rfl
  rw [test]
  split
  · have pad : toBits w n++List.replicate (d-w) false=toBits d n :=
      RSATDF.InvModP.word_eq (by simp;omega) (by rw [RSATDF.InvModP.val_append_rep,ModArith.toBits_lt_val hw])
    let rr := toBits (ShamirQuotient.K d) (X%n)
    have rem := save_run (sizes w d) (divArg w d) (remStage d) ws rr hl (by
      simpa [divArg,eval,ws,remStage,rr,pad] using CurveRemainder.run_machine d X n hx
        (hw.trans_le (Nat.pow_le_pow_right (by decide) hwd)) (by omega))
    let res : ZMod n := (↑(u⁻¹):ZMod n)*(X:ZMod n)
    obtain ⟨y,hy,out⟩ := RSAFDHUnblind.extract w n 1 hw hn u (X:ZMod n) res (by
      simp only [res,pow_one,←mul_assoc,←Units.val_mul];simp)
    simp only [pow_one] at hy
    subst y
    have len : (rr::ws).map List.length=ShamirQuotient.K d::sizes w d := by simp [rr,hl]
    have wire := route_run _ (invArg w) _ len
    have fmt : eval id (encodeTuple (rr::ws)) (rr::ws) (invArg w)=
        encodeTuple [toBits w (u:ZMod n).val,toBits w n,toBits w (X:ZMod n).val] := by
      simp [invArg,eval_tuple,eval,rr,ws,ZMod.val_natCast,ModArith.take_toBits _ _ _ (by unfold ShamirQuotient.K;omega : w≤ShamirQuotient.K d)]
    rw [fmt] at wire
    exact (followed _ _ _ _ rem).trans ((followed _ _ _ _ wire).trans
      ((followed (invStage w) _ _ _ out).trans (AccumulatorBinding.unbox_run w res.val)))
  · exact route_run _ (.literal []) ws hl

set_option maxHeartbeats 1800000 in
theorem uniform : ∃ C e : ℕ,∀ w d : ℕ,(finish w d).M.cost≤C*(w+d+1)^e := by
  let z := fun i : ℕ×ℕ => i.1+i.2
  have w : Poly z Prod.fst := linear (by intro i;dsimp [z];omega)
  have d : Poly z Prod.snd := linear (by intro i;dsimp [z];omega)
  have sub : Poly z (fun i => i.2-i.1) := d.of_le (fun _ => Nat.sub_le ..)
  have inv : Poly z (fun i => (invStage i.1).bound) := by
    obtain ⟨K,e,h⟩ := RSAFDHUnblindCost.uniform
    exact ((MerkleBounds.const K).mul ((w.add (MerkleBounds.const 1)).pow e)).of_le (fun i => h i.1)
  have rem : Poly z (fun i => (remStage i.2).bound) := by
    change Poly z (fun i => ShamirQuotient.bound i.2)
    unfold ShamirQuotient.bound ShamirQuotient.width ShamirQuotient.states ShamirQuotient.count
    with_reducible repeat' first | exact d | apply MerkleBounds.const | apply Poly.add | apply Poly.mul | apply Poly.pow
  have clip : Poly z (fun i => min i.1 (ShamirQuotient.K i.2)) := w.of_le (fun _ => min_le_left ..)
  have full : Poly z (fun i => (finish i.1 i.2).bound) := by
    unfold finish success
    apply GQExtractCost.branchP ?_ (GQCost.sqStage (GQCost.sv _ _ _ ?_ ?_ rem)
      (GQCost.sqStage (GQCost.rt _ _ ?_ ?_) (GQCost.sqStage inv (GQExtractCost.ub w)))) (GQCost.rt _ _ ?_ ?_)
    all_goals simp only [bytes,width,tuple,sizes,divArg,invArg,ShamirQuotient.K,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,List.length_replicate]
    all_goals with_reducible repeat' first | exact w | exact d | exact sub | exact clip | apply MerkleBounds.const | apply Poly.add | apply Poly.mul
    exact w.of_le (fun _ => min_le_left ..)
  obtain ⟨C,e,h⟩ := full
  exact ⟨C,e,fun w d => (finish w d).cost.trans (h (w,d))⟩
end Foundations.SAEPTerminalUnblind
