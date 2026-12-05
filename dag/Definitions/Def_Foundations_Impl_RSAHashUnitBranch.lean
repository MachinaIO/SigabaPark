import Definitions.Def_Foundations_Impl_RSAHashFactorBranch
import Definitions.Def_Foundations_Impl_RSAHashDifference

namespace Foundations.RSAHashUnitBranch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoot RSAHashStages RSAHashWires

def sizes (w B : ℕ) : List ℕ := [w,w,w,w,B,B]
noncomputable def diff (less : Bool) (B : ℕ) : Stage :=
  ⟨RSAHashDifference.machine less B,RSAHashDifference.bound less B,RSAHashDifference.cost less B⟩

def ratioArg : Expr := tuple [.cat (.reg 4) (.reg 1),.literal [true],.reg 4,.reg 1,.reg 3,.literal [true]]
def rootArg (B e : ℕ) : Expr := tuple [.reg 2,.literal (toBits (B+e.size) e),
  .cat (.reg 1) (.literal (List.replicate e.size false)),.reg 0,.reg 3,.literal [false],.literal [true]]

noncomputable def ordered (w B e : ℕ) : Stage :=
  let ks := sizes w B
  ShamirRoot.seq (save ks (.cat (.reg 5) (.reg 4)) (diff false B))
    (ShamirRoot.seq (save (B::ks) ratioArg (ShamirRoot.seq (signed w 1) (unbox w)))
      (ShamirRoot.seq (route (w::B::ks) (rootArg B e)) (ShamirRoot.seq (ShamirRoot.algorithm w (B+e.size)) (unbox w))))

def inputs {n : ℕ} (w B : ℕ) (Y A A' : (ZMod n)ˣ) (b b' : ℕ) :=
  [toBits w n,toBits w (Y:ZMod n).val,toBits w (A:ZMod n).val,toBits w (A':ZMod n).val,toBits B b,toBits B b']

theorem ordered_run {n : ℕ} [NeZero n] (w B e : ℕ) (Y A A' X : (ZMod n)ˣ) (b b' : ℕ)
    (hn : 1<n) (hw : n<2^w) (hB : 0<B) (hb : b<b') (hb' : b'<2^B) (he : e.Prime)
    (hbe : 2^B≤e) (hcol : A^e*Y^b=A'^e*Y^b') (hX : X^e=Y)
    (hinj : Function.Injective (fun z : (ZMod n)ˣ => z^e)) :
    (ordered w B e).M.run (encodeTuple (inputs w B Y A A' b b')) = PMF.pure (toBits w (X:ZMod n).val) := by
  let ws := inputs w B Y A A' b b'
  let f := b'-b
  let r := A/A'
  let rwrd := toBits w (r:ZMod n).val
  have hws : ws.map List.length = sizes w B := by simp [ws,inputs,sizes]
  have hfb : f<2^B := (Nat.sub_le ..).trans_lt hb'
  have hf : f<e := hfb.trans_le hbe
  have hfp : 0<f := Nat.sub_pos_of_lt hb
  have hc : f.Coprime e := (he.coprime_iff_not_dvd.mpr fun h => (Nat.not_le_of_lt hf) (Nat.le_of_dvd hfp h)).symm
  have hd := RSAHashDifference.run_machine false B b' b hB hb' (hb.trans hb') (by intro _;omega)
  have hd' : (save (sizes w B) (.cat (.reg 5) (.reg 4)) (diff false B)).M.run (encodeTuple ws) =
      PMF.pure (encodeTuple (toBits B f::ws)) := by
    apply save_run _ _ _ _ _ hws
    simpa [diff,eval,ws,inputs,f] using hd
  have hr := groupPower w 1 n hn hw A' A 1 (by decide) true
  have er : A*signedUnit true A'^1=r := by simp [r,signedUnit,div_eq_mul_inv]
  rw [er] at hr
  have hratio : (ShamirRoot.seq (signed w 1) (unbox w)).M.run (AccumulatorSignedPower.input w 1 n
      (A:ZMod n).val (A':ZMod n).val 1 true)=PMF.pure rwrd := by
    rw [followed _ _ _ _ hr]
    exact AccumulatorBinding.unbox_run w (r:ZMod n).val
  have hr' : (save (B::sizes w B) ratioArg (ShamirRoot.seq (signed w 1) (unbox w))).M.run
      (encodeTuple (toBits B f::ws))=PMF.pure (encodeTuple (rwrd::toBits B f::ws)) := by
    apply save_run _ _ _ _ _ (by simp [hws])
    simpa [ratioArg,eval_tuple,eval,ws,inputs,AccumulatorSignedPower.input,AccumulatorSignedPower.rest,
      encodeTuple_cons,encodeTuple_nil,toBits] using hratio
  have eqr : r^e=Y^f := by
    rw [show r=A/A' from rfl,div_pow,div_eq_iff_eq_mul]
    apply mul_right_cancel (b:=Y^b)
    calc A^e*Y^b=A'^e*Y^b' := hcol
         _ = A'^e*(Y^f*Y^b) := by rw [←pow_add,show f+b=b' by dsimp [f];omega]
         _ = (Y^f*A'^e)*Y^b := by ac_rfl
  have hef : e<2^(B+e.size) := (Nat.lt_size_self e).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hff : f<2^(B+e.size) := hfb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨z,hz,hrun⟩ := roots w (B+e.size) n (e:ℤ) (f:ℤ) r Y hn hw
    (by simpa using hef) (by simpa using hff) (by simpa using he.one_lt) (by simpa using hc) (by simpa using eqr)
  have hzX : z=X := hinj ((by simpa using hz : z^e=Y).trans hX.symm)
  subst z
  have hpad : toBits B f ++ List.replicate e.size false=toBits (B+e.size) f :=
    RSATDF.InvModP.word_eq (by simp) (by rw [RSATDF.InvModP.val_append_rep,ModArith.toBits_lt_val hfb])
  have hreq := route_run (w::B::sizes w B) (rootArg B e) (rwrd::toBits B f::ws) (by simp [rwrd,hws])
  have hreq' : (route (w::B::sizes w B) (rootArg B e)).M.run (encodeTuple (rwrd::toBits B f::ws)) =
      PMF.pure (request w (B+e.size) n e f r Y false true) := hreq.trans (by
    simp [rootArg,eval_tuple,eval,ws,inputs,hpad,request,rwrd])
  have req : (ShamirRoot.algorithm w (B+e.size)).M.run (request w (B+e.size) n e f r Y false true) =
      PMF.pure (encodeTuple [toBits w (X:ZMod n).val]) := by simpa [show ¬((f:ℤ)<0) by omega] using hrun
  change (ordered w B e).M.run (encodeTuple ws)=_
  rw [ordered,followed _ _ _ _ hd',followed _ _ _ _ hr',followed _ _ _ _ hreq']
  rw [followed _ _ _ _ req]
  exact AccumulatorBinding.unbox_run .. 

end Foundations.RSAHashUnitBranch
