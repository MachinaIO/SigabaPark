import Definitions.Def_Foundations_ThresholdBLSQuadratic

/-! Straight-line programs over two-coordinate field registers for G2 curve arithmetic. -/
namespace Foundations.ThresholdBLSQuadraticCode
open SigabaNeo SigabaNeo.Tape.Prog Cslib SigabaNeo.Lattices.Algo Turing Pairing CurveField RSAHashWires RSAHashStages ShamirRoot ThresholdBLSQuadratic
variable (P : Certified.Params)

def wire (x : F2) := encodeTuple (fields P.val.p [x.1,x.2])
def size := 4*(CurveField.W P.val.p)+2
theorem wire_len (x : F2) : (wire P x).length=size P := by
  simp [wire,fields,AdditivePad.word,size,CurveField.W,encodeTuple_cons,encodeTuple_nil,MultiTapeTM.length_frame]
  omega

inductive Source | reg (i : ℕ) | literal (x : F2)
def Source.read (a : Source) (v : List F2) := match a with | .reg i => v[i]?.getD (0,0) | .literal x => x
def Source.expr (a : Source) : Expr := match a with | .reg i => .reg i | .literal x => .literal (wire P x)
def Source.OK (a : Source) (n : ℕ) : Prop := match a with | .reg i => i<n | .literal x => BLSKeyEncoding.good P x

theorem Source.eval (a : Source) (v : List F2) (ok : a.OK P v.length) :
    eval id (encodeTuple (v.map (wire P))) (v.map (wire P)) (a.expr P)=wire P (a.read v) := by
  cases a with
  | reg i =>
    change i<v.length at ok
    simp [expr,RSAHashWires.eval,read,List.getElem?_eq_getElem ok]
  | literal x => simp [expr,RSAHashWires.eval,read]

theorem Source.reduced (a : Source) (v : List F2) (ok : a.OK P v.length)
    (h : ∀ x∈v,BLSKeyEncoding.good P x) : BLSKeyEncoding.good P (a.read v) := by
  cases a with
  | reg i =>
    change i<v.length at ok
    simpa [read,List.getElem?_eq_getElem ok] using h v[i] (List.getElem_mem ok)
  | literal x => exact ok

structure Instr where
  op : Operation
  left : Source
  right : Source

def Instr.val (i : Instr) (v : List F2) := value i.op P.val.p (i.left.read v) (i.right.read v)
def Instr.OK (i : Instr) (n : ℕ) := i.left.OK P n ∧ i.right.OK P n

def execute : List Instr → List F2 → List F2
 | [],v => v
 | i::is,v => execute is (i.val P v :: v)

def Valid : List Instr → ℕ → Prop
 | [],_ => True
 | i::is,n => i.OK P n ∧ Valid is (n+1)

def layout (n : ℕ) := List.replicate n (size P)
noncomputable def compile : List Instr → ℕ → Stage
 | [],n => route (layout P n) .input
 | i::is,n => ShamirRoot.seq (save (layout P n) (.cat (i.left.expr P) (i.right.expr P)) (stage P i.op))
     (compile is (n+1))

theorem lens (v : List F2) : (v.map (wire P)).map List.length=layout P v.length := by
  induction v with
  | nil => rfl
  | cons x xs ih => simpa [layout,wire_len,List.replicate_succ] using congrArg (List.cons (size P)) ih

theorem good (op : Operation) (x y : F2) : BLSKeyEncoding.good P (value op P.val.p x y) := by
  have hp := (Params.primes_of_check P.property.1).1.pos
  cases op <;> exact ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩

theorem run (code : List Instr) (v : List F2) (ok : Valid P code v.length)
    (h : ∀ x∈v,BLSKeyEncoding.good P x) :
    (compile P code v.length).M.run (encodeTuple (v.map (wire P)))=
      PMF.pure (encodeTuple ((execute P code v).map (wire P))) := by
  induction code generalizing v with
  | nil => exact route_run _ _ _ (lens P v)
  | cons i is ih =>
    have act := ThresholdBLSQuadratic.run P i.op _ _ (i.left.reduced P v ok.1.1 h) (i.right.reduced P v ok.1.2 h)
    have input : wire P (i.left.read v) ++ wire P (i.right.read v) =
        encodeTuple (fields P.val.p [(i.left.read v).1,(i.left.read v).2,(i.right.read v).1,(i.right.read v).2]) := by
      simp [wire,fields,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
    have forward := save_run (layout P v.length) (.cat (i.left.expr P) (i.right.expr P)) (stage P i.op)
      (v.map (wire P)) (wire P (i.val P v)) (lens P v)
    rw [compile,followed _ _ _ _ (forward (by
      simp only [RSAHashWires.eval,i.left.eval P v ok.1.1,i.right.eval P v ok.1.2,input]
      simpa only [wire,Instr.val] using act))]
    exact ih (i.val P v::v) ok.2 (by intro x hx;rcases List.mem_cons.mp hx with rfl|hx;exact good ..;exact h x hx)

end Foundations.ThresholdBLSQuadraticCode
