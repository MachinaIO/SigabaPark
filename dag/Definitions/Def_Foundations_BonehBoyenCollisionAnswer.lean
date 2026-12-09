import Definitions.Def_Foundations_BonehBoyenStrongDHAnswer
import Definitions.Def_Foundations_BonehBoyenPuncturedKeyGen
import Definitions.Def_Foundations_BonehBoyenPRFSigner

/-! # Clocked q-SDH extraction from colliding signed and forged tags
In the embedding with the secret coefficient on the opposite side, a
collision reveals that coefficient using only the two public pairs.
Choose c=1-a so the required inverse point is the fixed generator. The
program never receives a or a discrete logarithm of a signature point.
-/
namespace Foundations.BonehBoyen.CollisionAnswer
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open RSAHashWires RSAHashStages ShamirRoot CurveField PuncturedPoints

def code (second : Bool) : List Instr :=
  (if second then [⟨.times,.r 1,.r 2⟩,⟨.times,.r 4,.r 1⟩,⟨.minus,.r 1,.r 0⟩,
    ⟨.minus,.r 6,.r 4⟩] else [⟨.minus,.r 2,.r 0⟩,⟨.minus,.r 2,.r 4⟩]) ++
    [⟨.fermat,.r 0,.c 0⟩,⟨.times,.r 2,.r 0⟩,⟨.minus,.c 1,.r 0⟩]

def recovered {F : Type} [Field F] (second : Bool) (m r n t : F) :=
  if second then (r*n-t*m)/(t-r) else (n-m)/(r-t)

def emit (P : CP) := Expr.cat (.take (Sampler.width P.val.q) (.reg 0)) (.literal (P.val.g1 1))
noncomputable def stage (P : CP) (second : Bool) := seq (compile P.val.q (code second) 4)
  (route (sizes P.val.q ((code second).length+4)) (emit P))

theorem run (P : CP) (hq : 3<P.val.q) (second : Bool) (m r n t : F P) :
    let c := 1-recovered second m r n t
    (stage P second).M.run (encodeTuple (fields P.val.q [m.val,r.val,n.val,t.val])) =
      PMF.pure (P.val.curve.desc.encScalar c.val ++ P.val.g1 1) := by
  dsimp only
  let p := P.val.q
  let C : DLog.ECParams := {P.val.curve with p:=p}
  letI : Fact C.p.Prime := prime P
  have inv (x : F P) : DLog.ECParams.invm p x.val=x⁻¹.val := by
    have h := CurveModel.cast_inv C hq x.val
    change ((DLog.ECParams.invm p x.val : ℕ) : F P)=(x.val:F P)⁻¹ at h
    simp only [ZMod.natCast_zmod_val] at h
    have ht : DLog.ECParams.invm p x.val<p := by rw [DLog.ECParams.invm,DLog.powMod_eq];exact Nat.mod_lt _ (by omega)
    have e := congrArg ZMod.val h
    rw [ZMod.val_natCast] at e
    exact (Nat.mod_eq_of_lt ht).symm.trans e
  have sub (x y : F P) : DLog.ECParams.subm p x.val y.val=(x-y).val := by
    have h := CurveModel.cast_sub p x.val y.val (by omega)
    simp only [ZMod.natCast_zmod_val] at h
    have ht : DLog.ECParams.subm p x.val y.val<p := Nat.mod_lt _ (by omega)
    have e := congrArg ZMod.val h
    rw [ZMod.val_natCast] at e
    exact (Nat.mod_eq_of_lt ht).symm.trans e
  have one : (1:F P).val=1 := ZMod.val_one'' (by omega)
  have onem (x : F P) : DLog.ECParams.subm p 1 x.val=(1-x).val := by rw [←one];exact sub _ _
  let xs := [m.val,r.val,n.val,t.val]
  have ok := law p (by omega) (code second) xs (by cases second <;> simp [xs,code,Valid,Instr.OK,Arg.OK])
    (by simp [xs,p,ZMod.val_lt])
  let result := fields p (execute p (code second) xs)
  have len : result.map List.length=sizes p ((code second).length+4) := by
    rw [show result=fields p (execute p (code second) xs) from rfl,lens,CurveAffine.execute_len]
    rfl
  have head : result[0]?.getD []=word p (1-recovered second m r n t).val := by
    cases second <;> simp [result,xs,code,fields,execute,Instr.value,Arg.get,Op.get,Op.times,Op.minus,Op.fermat,
      recovered,←ZMod.val_mul,div_eq_mul_inv,sub,inv,onem,p,Nat.mod_eq_of_lt (by omega : 1<P.val.q)]
  change (compile p (code second) 4).M.run (encodeTuple (fields p xs))=PMF.pure (encodeTuple result) at ok
  rw [stage,followed _ _ _ _ ok,route_run _ _ _ len]
  simp [emit,eval,head,PRFSigner.take_scalar P.val (by omega),p]

theorem accepted (P : CP) (hq : 3<P.val.q) (second : Bool) (a m r n t : F P)
    (fresh : (m,r)≠(n,t))
    (collision : if second then r≠0 ∧ t≠0 ∧ (m+a)/r=(n+a)/t else m+a*r=n+a*t) :
    (stage P second).M.cost≤(stage P second).bound ∧
    ((stage P second).M.run (encodeTuple (fields P.val.q [m.val,r.val,n.val,t.val]))).support ⊆
      SearchWrapper.sdhOK P.val a.val := by
  have eq : a=recovered second m r n t := by
    have coll := RootSchedule.collision a a m r n t fresh
    cases second with
    | false => exact (coll.1 collision).2
    | true => exact (coll.2 collision.1 collision.2.1 collision.2.2).2
  let c : F P := 1-a
  have one : (1:F P).val=1 := ZMod.val_one'' (by omega)
  have modEq : (a.val+c.val)%P.val.q=1 := by
    rw [←ZMod.val_add,show a+c=1 by dsimp [c];ring,one]
  refine ⟨(stage P second).cost,?_⟩
  intro w hw
  rw [run P hq second m r n t,←eq,PMF.mem_support_pure_iff] at hw
  refine ⟨c.val,ZMod.val_lt c,by omega,?_⟩
  rw [DLog.powMod_eq,Nat.pow_mod (a.val+c.val),modEq,one_pow,Nat.mod_eq_of_lt (by omega : 1<P.val.q)]
  exact hw
end Foundations.BonehBoyen.CollisionAnswer
