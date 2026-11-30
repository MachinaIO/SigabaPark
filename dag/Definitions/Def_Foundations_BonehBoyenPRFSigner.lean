import Definitions.Def_Foundations_BonehBoyenSignMachine

/-!
# Clocked postprocessing for the PRF-based strong signature

Boneh–Shoup Theorem 15.3. After converting the PRF answer to a residue,
the program takes the four field elements α, β, m, r. It selects the
special signature (β,1) for m=α and otherwise computes and encodes the
nonce and the source-group element of equation (15.20).
-/
namespace Foundations.BonehBoyen.PRFSigner
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSAHashStages RSAHashWires ShamirRoot CurveField

def code : List Instr :=
  [⟨.minus,.r 0,.r 2⟩,⟨.fermat,.r 0,.c 0⟩,
   ⟨.minus,.r 3,.r 5⟩,⟨.times,.r 0,.r 1⟩]
def exponent (g : Group) (a b m r : ℕ) := subScalar g b r * inverse g (subScalar g a m) % g.q
def curveArgs (g : Group) := tuple [.reg 0,.literal (g.curve.encPoint g.curve.gen),
  .literal (g.curve.encPoint none)]
def frameResult (g : Group) (r y : Expr) := tuple [tuple [.take (Sampler.width g.q) r,y]]

noncomputable def ordinary (g : Group) : Stage :=
  ShamirRoot.seq (compile g.q code 4)
    (ShamirRoot.seq (save (sizes g.q 8) (curveArgs g) (CurveScalar.machine g.curve g.q.size))
      (route (CurvePoint.size g.curve::sizes g.q 8) (frameResult g (.reg 8) (.reg 0))))

noncomputable def special (g : Group) := route (sizes g.q 4)
  (frameResult g (.reg 1) (.literal (g.curve.encPoint none)))

noncomputable def core (g : Group) :=
  let ks := sizes g.q 4
  let ord := ordinary g
  CurveCase.chooseBranch ks (CurveCase.less g.q 4 (.r 0) (.r 2)) ord
    (CurveCase.chooseBranch ks (CurveCase.less g.q 4 (.r 2) (.r 0)) ord (special g))

theorem take_scalar (g : Group) (hq : 1<g.q) (v : ℕ) :
    (word g.q v).take (Sampler.width g.q)=g.curve.desc.encScalar v := by
  have h := Nat.lt_size.mpr (Nat.log2_self_le (by omega : g.q≠0))
  rw [DLog.GroupDesc.encScalar,DHM.bitsLE_eq_toBits]
  exact ModArith.take_toBits _ _ _ (by change g.q.log2+1≤g.q.size+1;omega)

theorem normal_run (g : Group) (hv : g.curve.Valid) (hq : 1<g.q) (a b m r : Fin g.q) :
    (ordinary g).M.run (encodeTuple (fields g.q [a.val,b.val,m.val,r.val])) =
      PMF.pure (encodeTuple [SignMachine.signature g r (base g (exponent g a b m r))]) := by
  let vs := [a.val,b.val,m.val,r.val]
  let e := exponent g a b m r
  let zs := fields g.q (execute g.q code vs)
  have ok := law g.q hq code vs (by change Valid code 4; simp [code,Valid,Instr.OK,Arg.OK])
    (by simp [vs,a.isLt,b.isLt,m.isLt,r.isLt])
  change (compile g.q code 4).M.run _=PMF.pure (encodeTuple zs) at ok
  have l : zs.map List.length=sizes g.q 8 := by dsimp only [zs];rw [lens,CurveAffine.execute_len];rfl
  have ze : zs[0]?.getD [] = word g.q e := by
    simp [zs,vs,fields,execute,code,Instr.value,Arg.get,Op.get,Op.minus,Op.times,Op.fermat,
      e,exponent,subScalar,inverse,DLog.ECParams.invm]
  have zr : zs[7]?.getD [] = word g.q r := by rfl
  have he : e<2^(g.q.size+1) := by
    have hh : e<g.q := Nat.mod_lt _ (by omega)
    have := Nat.lt_size_self g.q
    rw [pow_succ];omega
  have red : CurvePoint.reduced g.curve g.curve.gen := ⟨hv.2.2.2.2.2.1,hv.2.2.2.2.2.2.1⟩
  have raw := (CurveScalar.performance g.curve hv g.q.size e g.curve.gen he red).2
  have args : eval id (encodeTuple zs) zs (curveArgs g) =
      encodeTuple (CurveRound.registers g.curve g.q.size e g.curve.gen none) := by
    simp [curveArgs,eval_tuple,eval,ze,CurveRound.registers,AdditivePad.word,W,AdditivePad.width]
  have call := save_run _ _ _ _ _ l (args ▸ raw)
  let z := g.curve.encPoint (base g e)
  have l' : (z::zs).map List.length = CurvePoint.size g.curve::sizes g.q 8 := by simp [z,l,CurvePoint.point_len]
  rw [ordinary,followed _ _ _ _ ok,followed _ _ _ _ call]
  change (route _ _).M.run (encodeTuple (z::zs)) = _
  rw [route_run _ _ _ l']
  simp [frameResult,eval_tuple,eval,zr,z,e,SignMachine.signature,take_scalar g hq]

def answer (g : Group) (a b m r : ℕ) :=
  if a=m then SignMachine.signature g b none else SignMachine.signature g r (base g (exponent g a b m r))

theorem run (g : Group) (hv : g.curve.Valid) (hq : 1<g.q) (a b m r : Fin g.q) :
    (core g).M.run (encodeTuple (fields g.q [a.val,b.val,m.val,r.val])) =
      PMF.pure (encodeTuple [answer g a b m r]) := by
  let vs := [a.val,b.val,m.val,r.val]
  have l := lens g.q vs
  have bounds : ∀ x ∈ vs, x<g.q := by simp [vs,a.isLt,b.isLt,m.isLt,r.isLt]
  have f := CurveCase.run_less g.q hq vs bounds (.r 0) (.r 2) (by simp [vs,Arg.OK]) (by simp [vs,Arg.OK])
  have rev := CurveCase.run_less g.q hq vs bounds (.r 2) (.r 0) (by simp [vs,Arg.OK]) (by simp [vs,Arg.OK])
  change (CurveCase.less g.q 4 _ _).M.run _ = PMF.pure [decide (a.val<m.val)] at f
  change (CurveCase.less g.q 4 _ _).M.run _ = PMF.pure [decide (m.val<a.val)] at rev
  change (fields g.q vs).map List.length = sizes g.q 4 at l
  rw [core,CurveCase.run_branch _ _ _ _ _ l _ f]
  rcases lt_trichotomy a.val m.val with h|h|h
  · simpa [h,answer,ne_of_lt h] using normal_run g hv hq a b m r
  · simp only [h,lt_irrefl,decide_false,Bool.false_eq_true,ite_false]
    rw [CurveCase.run_branch _ _ _ _ _ l _ rev]
    simp only [h,lt_irrefl,decide_false,Bool.false_eq_true,ite_false]
    rw [special,route_run _ _ _ l]
    simp [frameResult,eval_tuple,eval,vs,fields,answer,h,take_scalar g hq,SignMachine.signature]
  · simp only [not_lt_of_gt h,decide_false,Bool.false_eq_true,ite_false]
    rw [CurveCase.run_branch _ _ _ _ _ l _ rev]
    simpa [h,answer,ne_of_gt h] using normal_run g hv hq a b m r

end Foundations.BonehBoyen.PRFSigner
