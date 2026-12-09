import Definitions.Def_Foundations_BonehBoyenPuncturedTape

/-! # Complete clocked off-target extraction for the selective simulator
The tape receives target, query identity, two setup shifts, the fresh mask,
and the two public DBDH source points. A field straight-line program computes
all five multiply-and-add coefficients before the curve circuit is invoked.
-/
namespace Foundations.BonehBoyen.PuncturedKeyGen
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSAHashWires RSAHashStages ShamirRoot CurveField PuncturedPoints

def code : List Instr := [⟨.minus,.r 1,.r 0⟩,⟨.fermat,.r 0,.c 0⟩,
  ⟨.minus,.c 0,.r 0⟩,⟨.times,.r 0,.r 5⟩,⟨.times,.r 3,.r 8⟩,
  ⟨.times,.r 7,.r 9⟩,⟨.plus,.r 0,.r 9⟩]
def pick (P : CP) := tuple ([0,2,3,4,11].map fun i => Expr.take (P.val.q.log2+1) (.reg i))
noncomputable def coefficients (P : CP) := ShamirRoot.seq (compile P.val.q code 5)
  (route (sizes P.val.q 12) (pick P))
def raw (P : CP) (i j κ δ t : F P) := fields P.val.q [i.val,j.val,κ.val,δ.val,t.val]
def short (P : CP) (i j κ δ t : F P) :=
  [PuncturedTape.word P (δ+κ*t),PuncturedTape.word P ((j-i)*t),PuncturedTape.word P (-κ/(j-i)),
   PuncturedTape.word P (-1/(j-i)),PuncturedTape.word P t]

theorem scalar_run (P : CP) (hq : 3<P.val.q) (i j κ δ t : F P) :
    (coefficients P).M.run (encodeTuple (raw P i j κ δ t)) =
      PMF.pure (encodeTuple (short P i j κ δ t)) := by
  let p := P.val.q
  let C : DLog.ECParams := {P.val.curve with p:=p}
  letI : Fact C.p.Prime := prime P
  have inv (x : F P) : DLog.ECParams.invm p x.val=x⁻¹.val := by
    have h := CurveModel.cast_inv C hq x.val
    change ((DLog.ECParams.invm p x.val : ℕ) : F P)=(x.val:F P)⁻¹ at h
    simp only [ZMod.natCast_zmod_val] at h
    have ht : DLog.ECParams.invm p x.val < p := by
      rw [DLog.ECParams.invm,DLog.powMod_eq];exact Nat.mod_lt _ (by omega)
    have e := congrArg ZMod.val h
    rw [ZMod.val_natCast] at e
    exact (Nat.mod_eq_of_lt ht).symm.trans e
  have sub (x y : F P) : DLog.ECParams.subm p x.val y.val=(x-y).val := by
    have h := CurveModel.cast_sub p x.val y.val (by omega)
    simp only [ZMod.natCast_zmod_val] at h
    have ht : DLog.ECParams.subm p x.val y.val < p := by
      unfold DLog.ECParams.subm;exact Nat.mod_lt _ (by omega)
    have e := congrArg ZMod.val h
    rw [ZMod.val_natCast] at e
    exact (Nat.mod_eq_of_lt ht).symm.trans e
  have neg (x : F P) : DLog.ECParams.subm p 0 x.val=(-x).val := by simpa using sub 0 x
  let vs := [i.val,j.val,κ.val,δ.val,t.val]
  have out := law p (by omega) code vs (by simp [code,vs,Valid,Instr.OK,Arg.OK])
    (by simp [vs,p,ZMod.val_lt])
  have trimmed (x : F P) : (word p x.val).take (P.val.q.log2+1) = PuncturedTape.word P x := by
    apply ModArith.take_toBits
    have h := Nat.lt_size.mpr (Nat.log2_self_le (by omega : P.val.q≠0))
    change P.val.q.log2+1≤P.val.q.size+1;omega
  let d := j-i
  have regs : execute p code vs =
      [(δ+κ*t).val,(κ*t).val,(d*t).val,(-κ/d).val,(-1/d).val,d⁻¹.val,d.val]++vs := by
    dsimp only [vs,code,execute,Instr.value,Arg.get,Op.get,Op.plus,Op.times,Op.fermat,Op.minus,d]
    simp [sub,inv,neg,←ZMod.val_mul,←ZMod.val_add,div_eq_mul_inv,mul_comm,add_comm,p]
  change (compile P.val.q code 5).M.run (encodeTuple (raw P i j κ δ t))=PMF.pure (encodeTuple (fields p (execute p code vs))) at out
  rw [coefficients,followed _ _ _ _ out,regs]
  rw [route_run _ _ _ (by rw [lens];rfl)]
  simp [pick,eval_tuple,eval,fields,vs,short,d,trimmed]

def slots (P : CP) := sizes P.val.q 5 ++ [CurvePoint.size P.val.curve,CurvePoint.size P.val.curve]
def pack (P : CP) := bytes (List.replicate 5 (P.val.q.log2+1))
def scalarArg := tuple [.reg 0,.reg 1,.reg 2,.reg 3,.reg 4]
def join := Expr.cat (.reg 0) (tuple [.reg 6,.reg 7])
noncomputable def stage (P : CP) := ShamirRoot.seq (save (slots P) scalarArg (coefficients P))
  (ShamirRoot.seq (route (pack P::slots P) join) (PuncturedTape.stage P))

theorem run (P : CP) (hq : 3<P.val.q) (a b i j κ δ t : F P) :
    let ks := PuncturedPoints.key P (pt P a) (pt P b) i j κ δ t
    (stage P).M.cost≤(stage P).bound ∧
    (stage P).M.run (encodeTuple (raw P i j κ δ t++[P.val.g1 a.val,P.val.g1 b.val])) =
      PMF.pure (encodeTuple [encodeTuple [P.val.curve.encPoint ks.1,P.val.curve.encPoint ks.2]]) := by
  refine ⟨(stage P).cost,?_⟩
  let xs := raw P i j κ δ t++[P.val.g1 a.val,P.val.g1 b.val]
  let y := encodeTuple (short P i j κ δ t)
  have h1 (v : F P) : (P.val.g1 v.val).length=CurvePoint.size P.val.curve := CurvePoint.point_len ..
  have len : xs.map List.length=slots P := by simp [xs,raw,lens,slots,h1]
  have saved := save_run (slots P) scalarArg (coefficients P) xs y len
    (show (coefficients P).M.run _ = PMF.pure y from scalar_run P hq i j κ δ t)
  have lens' : (y::xs).map List.length=pack P::slots P := by
    simp [y,enc_len,short,PuncturedTape.word,pack,len]
  have joined := route_run _ join (y::xs) lens'
  have same : eval id (encodeTuple (y::xs)) (y::xs) join = encodeTuple
      (PuncturedTape.input P (δ+κ*t) ((j-i)*t) (-κ/(j-i)) (-1/(j-i)) t (P.val.g1 a.val) (P.val.g1 b.val)) := by
    simp [join,eval,eval_tuple,xs,raw,fields,y,short,PuncturedTape.input,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [stage,followed _ _ _ _ saved,followed _ _ _ _ (joined.trans (congrArg PMF.pure same))]
  exact (PuncturedTape.extraction P a b i j κ δ t).2
end Foundations.BonehBoyen.PuncturedKeyGen
