import Definitions.Def_Foundations_ThresholdBLSTwistWire
import Definitions.Def_Foundations_CurveAffine

/-! Fixed field instruction sequences for arithmetic on the twist coordinates. -/
namespace Foundations.ThresholdBLSQuadratic
open SigabaNeo Turing CurveField CurveAffine RSAHashWires RSAHashStages Pairing
inductive Operation | plus | minus | times | inverse

def value : Operation → ℕ → F2 → F2 → F2
  | .plus,p,x,y => F2.add p x y
  | .minus,p,x,y => F2.sub p x y
  | .times,p,x,y => F2.mul p x y
  | .inverse,p,x,_ => F2.inv p x

def code : Operation → List Instr
  | .plus => [⟨.plus,(.r 0),(.r 2)⟩,
      ⟨.plus,(.r 2),(.r 4)⟩]
  | .minus => [⟨.minus,(.r 0),(.r 2)⟩,
      ⟨.minus,(.r 2),(.r 4)⟩]
  | .times => [⟨.times,(.r 0),(.r 2)⟩,
      ⟨.times,(.r 2),(.r 4)⟩,
      ⟨.minus,(.r 1),(.r 0)⟩,
      ⟨.times,(.r 3),(.r 6)⟩,
      ⟨.times,(.r 5),(.r 6)⟩,
      ⟨.plus,(.r 1),(.r 0)⟩]
  | .inverse => [⟨.times,(.r 0),(.r 0)⟩,
      ⟨.times,(.r 2),(.r 2)⟩,
      ⟨.plus,(.r 1),(.r 0)⟩,
      ⟨.fermat,(.r 0),(.c 0)⟩,
      ⟨.times,(.r 5),(.r 0)⟩,
      ⟨.minus,(.c 0),(.r 0)⟩,
      ⟨.times,(.r 6),(.r 2)⟩]

def out : Operation → Expr
  | .plus => tuple [.reg 1,.reg 0]
  | .minus => tuple [.reg 1,.reg 0]
  | .times => tuple [.reg 3,.reg 0]
  | .inverse => tuple [.reg 0,.reg 1]

noncomputable def stage (P : Certified.Params) (op : Operation) := emit P.val.curve (code op) 4 (out op)

theorem run (P : Certified.Params) (op : Operation) (x y : F2)
    (hx : BLSKeyEncoding.good P x) (hy : BLSKeyEncoding.good P y) :
    (stage P op).M.run (encodeTuple (fields P.val.p [x.1,x.2,y.1,y.2])) =
      PMF.pure (encodeTuple (fields P.val.p [(value op P.val.p x y).1,(value op P.val.p x y).2])) := by
  have hp := (Params.primes_of_check P.property.1).1.one_lt
  have hs : ∀ v∈[x.1,x.2,y.1,y.2],v<P.val.p := by simpa using And.intro hx.1 ⟨hx.2,hy.1,hy.2⟩
  have hw : Valid (code op) 4 := by cases op <;> simp [Valid,code,Instr.OK,Arg.OK]
  apply (emit_run P.val.curve hp (code op) [x.1,x.2,y.1,y.2] hw hs (out op)).trans
  apply congrArg PMF.pure
  have add (p m n) : Op.plus.get p m n=(m+n)%p := rfl
  have sub (p m n) : Op.minus.get p m n=DLog.ECParams.subm p m n := rfl
  have mul (p m n) : Op.times.get p m n=m*n%p := rfl
  have inv (p m n) : Op.fermat.get p m n=DLog.ECParams.invm p m := rfl
  cases op <;> simp only [out,code,execute,Instr.value,Arg.get_r,Arg.get_c,add,sub,mul,inv,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,fields,List.map_cons,List.map_nil,
    eval_tuple,eval,List.map_id_fun,id_eq,value,F2.add,F2.sub,F2.mul,F2.inv,Params.p]
  all_goals simp [DLog.ECParams.subm,Nat.mod_mod,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod,Nat.mul_mod_mod]

end Foundations.ThresholdBLSQuadratic
