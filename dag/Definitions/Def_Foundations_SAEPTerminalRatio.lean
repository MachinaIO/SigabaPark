import Definitions.Def_Foundations_SAEPBoundedTerminal
import Definitions.Def_Foundations_RSAFDHUnblindCost

/-! The first arithmetic stage of terminal decoding, on the actual variable-
length two-prediction output frame. Compute v/u modulo the runtime RSA
modulus and carry both predictor replies and the original context onward. -/
namespace Foundations.SAEPTerminalRatio
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing ROM
open GGMHM GlueP RSAHashStages RSAHashWires MerkleBounds SAEPBlindedPredictions

def caps (w e t : ℕ) := 32*(w+e+t+1)
noncomputable def rotate (L : ℕ) := parseM [1,2,3] (frmL 41 L [3,1,2]) (L+1) L

theorem rotated (L : ℕ) (s r c : Word) (len : (encodeTuple [s,r,c]).length≤L) :
    (rotate L).run (encodeTuple [s,r,c])=PMF.pure (encodeTuple [c,s,r]) := by
  have bound := len; rw [PRFMAC.length_three] at bound
  rw [rotate,run_parseM _ (by unfold Reserved;decide) _ (lf_frmL ..) (cf_frmL ..) _ _ _ rfl
    (by intro x hx;simp at hx;rcases hx with rfl|rfl|rfl <;> omega) len]
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by simp [ld,updApp];omega)]
  simp [ld,updApp]

def feed : Expr := .cat (.framed (tuple [.reg 4,.reg 2,.reg 5])) .input
noncomputable def routeCtx (w e : ℕ) := route (sizes w e) feed
noncomputable def ratio (w e t : ℕ) := (routeCtx w e).M.andThenLin
  (Carry.onFirst (RSAFDHUnblind.machine w) (caps w e t))
noncomputable def machine (w e t : ℕ) := (rotate (caps w e t)).andThenLin
  (Carry.onFirst (ratio w e t) (caps w e t))

theorem run (w E t n y e : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^w) (u v : (ZMod n)ˣ)
    (r s : Word) (hr : r.length≤t) (hs : s.length≤t) :
    let c := ctx w E n y (u:ZMod n).val (v:ZMod n).val e
    let a := (v/u : (ZMod n)ˣ)
    (machine w E t).run (encodeTuple [s,r,c])=
      PMF.pure (encodeTuple [MultiTapeTM.frame (encodeTuple [toBits w (a : ZMod n).val])++c,s,r]) := by
  intro c a
  let arg := encodeTuple [toBits w (u:ZMod n).val,toBits w n,toBits w (v:ZMod n).val]
  let ws := toBits w (y*(v:ZMod n).val^e%n)::toBits w (y*(u:ZMod n).val^e%n)::
    SAEPBlindedImages.words w E n y (u:ZMod n).val (v:ZMod n).val e
  have lenC : c.length=12*w+2*E+7 := by simp [c,ctx,SAEPBlindedImages.words,encodeTuple_cons,encodeTuple_nil];omega
  have fit : (encodeTuple [s,r,c]).length≤caps w E t := by rw [PRFMAC.length_three,lenC];unfold caps;omega
  have fit' : (encodeTuple [c,s,r]).length≤caps w E t := by rw [PRFMAC.length_three,lenC];unfold caps;omega
  have la : arg.length=6*w+3 := by simp [arg,encodeTuple_cons,encodeTuple_nil];omega
  have frameFit : (MultiTapeTM.frame arg++c).length≤caps w E t := by simp [lenC,la,caps];omega
  obtain ⟨z,hz,hout⟩ := RSAFDHUnblind.extract w n 1 hw hn u (v:ZMod n) (a:ZMod n)
    (by rw [pow_one,pow_one,←Units.val_mul];congr 1;dsimp [a];rw [mul_comm,div_mul_cancel])
  simp only [pow_one] at hz
  subst z
  have routed : (routeCtx w E).M.run c=PMF.pure (MultiTapeTM.frame arg++c) := by
    apply (route_run (sizes w E) feed ws (by simp [ws,SAEPBlindedImages.words,sizes])).trans
    simp [feed,ws,c,ctx,arg,SAEPBlindedImages.words,eval_tuple,eval,frame_id]
  have computed : (ratio w E t).run c=PMF.pure (MultiTapeTM.frame (encodeTuple [toBits w (a:ZMod n).val])++c) := by
    rw [ratio,Machine.run_andThenLin,routed,PMF.pure_bind,Carry.run_onFirst _ _ _ _ frameFit,hout,PMF.pure_map]
  rw [machine,Machine.run_andThenLin,rotated _ _ _ _ fit,PMF.pure_bind]
  change (Carry.onFirst _ _).run (MultiTapeTM.frame c++encodeTuple [s,r])=_
  rw [Carry.run_onFirst _ _ c (encodeTuple [s,r]) fit',computed,PMF.pure_map]
  rfl
variable {ι : Type} {z f g : ι → ℕ}
private theorem routeBound (a : Poly z f) (b : Poly z g) : Poly z (fun i => RSAHashWires.bound (f i) (g i)) := by
  let steps := (((a.add (const 6)).mul b).add (const 1))
  let states := (((const 60).mul steps).add a).add (const 5)
  let L := a.add (const 1)
  exact ((((((const 2).mul L).add (const 2)).add (steps.mul ((((const 2).mul L).add ((const 2).mul steps)).add (const 5)))).add (((const 2).mul (L.add steps)).add (const 2))).add ((((const 6).mul states).mul (const (3^9))).mul ((const 40).add states)))

theorem uniform : ∃ K d : ℕ,∀ w E t : ℕ,(machine w E t).cost≤K*(w+E+t+1)^d := by
  let z := fun i : ℕ×ℕ×ℕ => i.1+i.2.1+i.2.2
  have w : Poly z Prod.fst := linear (by intro i;dsimp [z];omega)
  have e : Poly z (fun i => i.2.1) := linear (by intro i;dsimp [z];omega)
  have t : Poly z (fun i => i.2.2) := linear (by intro i;dsimp [z];omega)
  have n : Poly z (fun i => caps i.1 i.2.1 i.2.2) :=
    (const 32).mul (((w.add e).add t).add (const 1))
  have wire : Poly z (fun i => (routeCtx i.1 i.2.1).bound) := by
    apply routeBound
    all_goals simp only [bytes,sizes,feed,width,tuple,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    all_goals with_reducible repeat' first | exact w | exact e | apply const | apply Poly.add | apply Poly.mul
  have carry (M : ℕ×ℕ×ℕ → Machine) (h : Poly z (fun i => (M i).cost)) :
      Poly z (fun i => (Carry.onFirst (M i) (caps i.1 i.2.1 i.2.2)).cost) :=
    ((((const 4).mul n).add (const 15921400)).mul h).of_le (fun _ => Carry.cost_onFirst_le ..)
  have chain (M N : ℕ×ℕ×ℕ → Machine) (h : Poly z (fun i => (M i).cost)) (j : Poly z (fun i => (N i).cost)) :
      Poly z (fun i => ((M i).andThenLin (N i)).cost) :=
    (((const 500000).mul h).mul j).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
  obtain ⟨K,d,h⟩ := RSAFDHUnblindCost.uniform
  have inv := ((const K).mul ((w.add (const 1)).pow d)).of_le (fun i : ℕ×ℕ×ℕ => h i.1)
  have rot (L : ℕ) : (rotate L).cost≤KM*(130*(L+1))^2 := by
    apply (cost_parseM_le _ (lf_frmL ..) _ _).trans
    apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left;simp [pcount_frmL];omega
  have bound := ((const KM).mul (((const 130).mul (n.add (const 1))).pow 2)).of_le
    (fun i : ℕ×ℕ×ℕ => rot (caps i.1 i.2.1 i.2.2))
  have all : Poly z (fun i => (machine i.1 i.2.1 i.2.2).cost) :=
    chain _ _ bound (carry _ (chain _ _ (wire.of_le fun i => (routeCtx i.1 i.2.1).cost) (carry _ inv)))
  obtain ⟨C,d,ineq⟩ := all
  exact ⟨C,d,fun w E t => ineq (w,E,t)⟩
end Foundations.SAEPTerminalRatio
