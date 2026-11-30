import Definitions.Def_Foundations_Yao_QueryGrammar

/-! Flattened bit layout of nested circuit, gate and input frames. An encoded
unary index becomes one run of ones followed by a zero at the appropriate depth. -/
namespace Foundations.Yao.QueryBytes
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling Turing MultiTapeTM QueryGrammar

def cell (d : ℕ) (b : Bool) : Word := List.replicate (2^d-1) true ++ [b]
def enc (d : ℕ) (w : Word) := w.flatMap (cell d)
def mark (d : ℕ) := cell d false
def index (d a : ℕ) : Word := List.replicate (a*2^(d+1)+(2^d-1)) true ++ [false]
def gate (g : ℕ × ℕ) := index 3 g.1 ++ index 2 g.2

theorem cell_true (d : ℕ) : cell d true = List.replicate (2^d) true := by
  have h : 0 < 2^d := by positivity
  rw [cell,← List.replicate_one (a := true),← List.replicate_add]
  congr 1; omega

theorem cell_pair (d : ℕ) (b : Bool) : cell d true ++ cell d b = cell (d+1) b := by
  rw [cell_true]
  simp only [cell,← List.append_assoc,← List.replicate_add]
  have h : 0 < 2^d := by positivity
  congr 2; rw [pow_succ]; omega

theorem enc_frame (d : ℕ) (w : Word) : enc d (frame w) = enc (d+1) w ++ mark d := by
  induction w with
  | nil => simp [enc,mark,frame]
  | cons b w ih =>
    change cell d true ++ (cell d b ++ enc d (frame w)) = (cell (d+1) b ++ enc (d+1) w) ++ mark d
    rw [← List.append_assoc,cell_pair,ih,List.append_assoc]

theorem enc_unary (d a : ℕ) : enc d (unary a) = List.replicate (a*2^d) true := by
  induction a with
  | zero => simp [unary,enc]
  | succ a ih =>
    rw [unary,List.replicate_succ]
    change cell d true ++ enc d (unary a) = _
    rw [cell_true,ih,Nat.succ_mul,Nat.add_comm,List.replicate_add]

theorem enc_append (d : ℕ) (u v : Word) : enc d (u++v) = enc d u ++ enc d v := List.flatMap_append ..

theorem enc_index (d a : ℕ) : enc d (frame (unary a)) = index d a := by
  rw [enc_frame,enc_unary]
  simp only [index,mark,cell,List.replicate_add,List.append_assoc]

theorem enc_gate (g : ℕ × ℕ) : enc 2 (frame (encGate g)) = gate g := by
  rw [enc_frame]
  change enc 3 (frame (unary g.1) ++ unary g.2) ++ mark 2 = _
  rw [enc_append,enc_index,enc_unary]
  simp [gate,index,mark,cell,List.replicate_add,List.append_assoc]

theorem gates (gs : GateList) : enc 2 (encGates gs) = gs.flatMap gate := by
  induction gs with
  | nil => rfl
  | cons a gs ih =>
    change enc 2 (frame (encGate a) ++ encGates gs) = _
    rw [enc_append,enc_gate,ih]; rfl

theorem outs (os : List ℕ) : enc 2 (encodeTuple (os.map unary)) = os.flatMap (index 2) := by
  induction os with
  | nil => rfl
  | cons a os ih =>
    change enc 2 (frame (unary a) ++ encodeTuple (os.map unary)) = _
    rw [enc_append,enc_index,ih]; rfl

def body (f : Circuit) := f.gates.flatMap gate ++ mark 1 ++ f.outs.flatMap (index 2) ++ mark 1 ++ mark 0
def input (x : List Bool) := enc 1 x ++ mark 0

theorem enc_zero (w : Word) : enc 0 w = w := by induction w <;> simp_all [enc,cell]

theorem query (f : Circuit) (x y : List Bool) :
    encodeTuple [encCircuit f,x,y] = body f ++ input x ++ input y := by
  rw [← enc_zero (encodeTuple [_,_,_])]
  have hf : encCircuit f = encodeTuple [encGates f.gates,encodeTuple (f.outs.map unary)] := rfl
  rw [hf]
  simp only [encodeTuple_cons,encodeTuple_nil,List.append_nil]
  simp only [enc_append,enc_frame,Nat.reduceAdd,gates,outs,body,input,List.append_assoc]

end Foundations.Yao.QueryBytes
