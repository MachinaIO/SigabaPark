import Definitions.Def_Foundations_SigmaReplayTapeLayout

/-! Construct every replay job from one frozen coin word, the selection
bitmap and the original challenge tape. The circuit description follows the
public number of slots, including slots which were never selected. -/
namespace Foundations.SigmaReplayJobPreparation
open SigabaNeo Cslib SigmaReplayTapeLayout SigmaReplaySelectedKernel GQTape RSAHashWires RSAHashStages
open SigmaSessionInitTape SigmaSessionFiberQueue
def join : List Expr → Expr
  | [] => .literal []
  | a::as => .cat a (join as)
theorem join_run (rs : List Word) (x : Word) (es : List Expr) :
    eval id x rs (join es)=(es.map (eval id x rs)).flatten := by
  induction es with | nil => rfl | cons a es ih => simp [join,eval,ih]
def indices (B : ℕ) := List.ofFn fun j : Fin B => Expr.reg (j.val+2)
def jobArg {B : ℕ} (j : Fin B) :=
  tuple [.cat (.literal (selector j)) (.reg 0),join ((indices B).take j),
    .reg (j.val+2),join ((indices B).drop (j.val+1))]
def expr (B : ℕ) := tuple [.reg 1,join (List.ofFn fun i : Fin B => jobArg i)]
def lens (B h c : ℕ) := [c,B]++List.replicate B h
noncomputable def prep (B h c : ℕ) := route (lens B h c) (expr B)
def packet {h B : ℕ} (coins : Word) (ok : (Fin B → Chal h) → Fin B → Bool) (t : Fin B → Chal h) :=
  encodeTuple (coins::List.ofFn (ok t)::blocks t)
theorem law (x : Config) (coins : Word) (g : x.g=x.B+coins.length) (n : x.n=x.B*x.h)
    (jl : x.j=2*(x.g+x.n)+4) (cap : x.g≤x.cap ∧ x.n≤x.cap ∧ x.h≤x.cap)
    (ok : TapeOf x → Fin x.B → Bool) (t : TapeOf x) :
    (prep x.B x.h coins.length).M.run (packet coins ok t)=
      PMF.pure (inp (rows ok (enc (layout x coins g n jl cap)) t)) := by
  let rs := coins::List.ofFn (ok t)::blocks t
  let raw := encodeTuple rs
  have widths : rs.map List.length=lens x.B x.h coins.length := by
    simp [rs,lens,blocks,List.map_ofFn,Function.comp_def,List.ofFn_const]
  have index (i : Fin x.B) : eval id raw rs (.reg (i.val+2))=List.ofFn (t i) := by
    simp [eval,rs,blocks,List.getElem?_ofFn,i.isLt]
  have content : (indices x.B).map (eval id raw rs)=blocks t := by
    simp only [indices,List.map_ofFn,Function.comp_def,index,blocks]
  have job (i : Fin x.B) : eval id raw rs (jobArg i)=
      (enc (layout x coins g n jl cap)) (t,i) := by
    rw [jobArg,eval_tuple]
    simp only [List.map_cons,List.map_nil,join_run,List.map_take,List.map_drop,content,index]
    rw [show eval id raw rs (.cat (.literal (selector i)) (.reg 0))=selector i++coins by simp [eval,rs]]
    rfl
  have run := route_run _ (expr x.B) rs widths
  apply run.trans
  apply congrArg PMF.pure
  change eval id raw rs (expr x.B)=_
  rw [expr,eval_tuple]
  simp only [List.map_cons,List.map_nil,join_run,List.map_ofFn,Function.comp_def,job]
  simp [inp,rows,bits,data,List.map_ofFn,Function.comp_def,eval,rs]
end Foundations.SigmaReplayJobPreparation
