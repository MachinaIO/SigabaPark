import Definitions.Def_Foundations_BonehBoyenScalarMachine
import Definitions.Def_Foundations_CurveScalar

/-!
# Boneh–Boyen signing on clocked tapes

Section 15.5.4.1, pp. 642–643. The four field inputs are the master
scalars, the message and an admissible denominator. The scalar circuit
computes the nonce and the inverse denominator. A compiled double-and-add
loop then multiplies the secret base point. Its paired output is one
framed signature for the signature primitive. All routing, modular
arithmetic and point operations contribute to the stage bound.
-/
namespace Foundations.BonehBoyen.SignMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open ShamirRoot RSAHashWires RSAHashStages CurveField

/-- Registers start at [a,b,m,d]. Each operation prepends its result. -/
def code : List Instr :=
  [⟨.plus,.r 0,.r 2⟩,⟨.minus,.r 4,.r 0⟩,⟨.fermat,.r 3,.c 0⟩,
   ⟨.times,.r 1,.r 0⟩,⟨.fermat,.r 7,.c 0⟩]

def nonce (g : Group) (a b m d : ℕ) := subScalar g d (a+m)*inverse g b%g.q
def layout (g : Group) := [W g.q,W g.q,W g.q,W g.q,CurvePoint.size g.curve]

noncomputable def scalars (q : ℕ) :=
  ShamirRoot.seq (compile q code 4) (route (sizes q 9) (.cat (.reg 1) (.reg 0)))

theorem scalars_run (g : Group) (hq : 1<g.q) (a b m d : Fin g.q) :
    (scalars g.q).M.run (encodeTuple (fields g.q [a.val,b.val,m.val,d.val])) =
    PMF.pure (word g.q (nonce g a b m d) ++ word g.q (inverse g d)) := by
  have law' := law g.q hq code [a.val,b.val,m.val,d.val] (by simp [code,Valid,Instr.OK,Arg.OK])
    (by simp [a.isLt,b.isLt,m.isLt,d.isLt])
  norm_num only [List.length_cons,List.length_nil] at law'
  rw [scalars,followed _ _ _ _ law',route_run _ _ _ (by
    rw [lens,CurveAffine.execute_len]; rfl)]
  simp [code,execute,Instr.value,Op.get,Op.plus,Op.minus,Op.times,Op.fermat,Arg.get,fields,eval,
    nonce,subScalar,inverse,DLog.ECParams.invm,DLog.ECParams.subm]

def input (g : Group) (a b m d : ℕ) (H : Pairing.BasePoint) :=
  fields g.q [a,b,m,d] ++ [g.curve.encPoint H]

def args : Expr := tuple [.reg 0,.reg 1,.reg 2,.reg 3]
def curveArgs (g : Group) : Expr :=
  tuple [.drop (W g.q) (.reg 0),.reg 5,.literal (g.curve.encPoint none)]
def signature (g : Group) (r : ℕ) (v : Pairing.BasePoint) :=
  encodeTuple [g.curve.desc.encScalar r,g.curve.encPoint v]

noncomputable def core (g : Group) : Stage :=
  let ks := layout g
  let ls := 2*W g.q::ks
  ShamirRoot.seq (save ks args (scalars g.q))
    (ShamirRoot.seq (save ls (curveArgs g) (CurveScalar.machine g.curve g.q.size))
      (route (CurvePoint.size g.curve::ls)
        (tuple [tuple [.take (Sampler.width g.q) (.reg 1),.reg 0]])))

theorem core_run (g : Group) (hv : g.curve.Valid) (hq : 1<g.q) (a b m d : Fin g.q)
    (H : Pairing.BasePoint) (hH : CurvePoint.reduced g.curve H) :
    (core g).M.run (encodeTuple (input g a b m d H)) =
      PMF.pure (encodeTuple [signature g (nonce g a b m d) (g.curve.smul (inverse g d) H)]) := by
  let xs := input g a b m d H
  let r := nonce g a b m d
  let e := inverse g d
  let y := word g.q r ++ word g.q e
  let z := g.curve.encPoint (g.curve.smul e H)
  have l : xs.map List.length = layout g := by
    simp [xs,input,layout,fields,AdditivePad.word,CurvePoint.point_len]
  have ys : y.length = 2*W g.q := by simp [y,AdditivePad.word,two_mul]
  have es : e < 2^(g.q.size+1) := by
    have he : e<g.q := by simp [e,inverse,DLog.powMod_eq]; exact Nat.mod_lt _ (by omega)
    have := Nat.lt_size_self g.q
    rw [pow_succ];omega
  have s₁ := save_run _ args (scalars g.q) xs y l (by
    simpa [args,eval_tuple,eval,xs,input,fields,y,r,e] using scalars_run g hq a b m d)
  have l₁ : (y::xs).map List.length=2*W g.q::layout g := by simp [ys,l]
  have dropY : y.drop (W g.q) = word g.q e := by
    simpa only [y,W,AdditivePad.word,length_toBits] using List.drop_append_length (l₁ := word g.q r) (l₂ := word g.q e)
  have s₂ := save_run _ (curveArgs g) (CurveScalar.machine g.curve g.q.size) (y::xs) z l₁ (by
    simp only [curveArgs,eval_tuple,List.map_cons,List.map_nil,eval,xs,input,fields,List.map_id_fun,id_eq] 
    change (CurveScalar.machine _ _).M.run (encodeTuple [y.drop (W g.q),g.curve.encPoint H,
      g.curve.encPoint none])=_
    rw [dropY]
    exact (CurveScalar.performance g.curve hv g.q.size e H es hH).2)
  have l₂ : (z::y::xs).map List.length = CurvePoint.size g.curve::2*W g.q::layout g := by
    simp [z,l₁,ys,l,CurvePoint.point_len]
  rw [core,followed _ _ _ _ s₁,followed _ _ _ _ s₂,route_run _ _ _ l₂]
  have hbit : Sampler.width g.q ≤ W g.q := by
    have := Nat.lt_size.mpr (Nat.log2_self_le (by omega : g.q ≠ 0))
    change g.q.log2+1≤g.q.size+1; omega
  have takeY : y.take (Sampler.width g.q) = toBits (Sampler.width g.q) r := by
    rw [show y = toBits (W g.q) r ++ word g.q e from rfl,
      List.take_append_of_le_length (by simpa using hbit),ModArith.take_toBits _ _ _ hbit]
  change PMF.pure (encodeTuple [encodeTuple [y.take (Sampler.width g.q),z]]) = _
  rw [takeY]
  simp [z,r,e,signature,DLog.GroupDesc.encScalar,DHM.bitsLE_eq_toBits,Sampler.width,
    Pairing.Params.q,DLog.ECParams.desc]

end Foundations.BonehBoyen.SignMachine
