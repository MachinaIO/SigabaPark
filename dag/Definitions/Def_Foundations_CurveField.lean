import Definitions.Def_Foundations_AdditivePad_Machines
import Definitions.Def_Foundations_LogFieldShift
import Definitions.Def_Foundations_Impl_RSAHashStages

/-! # Straight-line finite-field arithmetic for short Weierstrass curves
Instructions retain intermediate residues in fixed-width little-endian frames.
Every addition, subtraction, multiplication and Fermat power invokes a
ModArith implementation. The input vector and intermediate results are
runtime data; the only literals in the program are public field constants.
-/
namespace Foundations.CurveField
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open ShamirRoot RSAHashWires RSAHashStages

abbrev W := AdditivePad.width
abbrev word := AdditivePad.word
def fields (p : ℕ) (xs : List ℕ) := xs.map (word p)
def sizes (p n : ℕ) := List.replicate n (W p)
theorem lens (p : ℕ) (xs : List ℕ) : (fields p xs).map List.length = sizes p xs.length := by
  induction xs <;> simp_all [fields,sizes,AdditivePad.word,List.replicate_succ]

structure Arg where
  reg : Bool
  index : ℕ
@[simp] def Arg.r (i : ℕ) : Arg := ⟨true,i⟩
@[simp] def Arg.c (v : ℕ) : Arg := ⟨false,v⟩
def Arg.get (p : ℕ) (xs : List ℕ) (a : Arg) :=
  if a.reg then xs[a.index]?.getD 0 else a.index%p
def Arg.expr (p : ℕ) (a : Arg) : Expr :=
  if a.reg then .reg a.index else .literal (word p (a.index%p))
def Arg.OK (n : ℕ) (a : Arg) : Prop := if a.reg then a.index<n else True
theorem Arg.read (p : ℕ) (xs : List ℕ) (a : Arg) (h : a.OK xs.length) :
    eval id (encodeTuple (fields p xs)) (fields p xs) (a.expr p)=word p (a.get p xs) := by
  obtain ⟨b,i⟩ := a
  cases b with
  | true => change i<xs.length at h; simp [Arg.get,Arg.expr,eval,fields,List.getElem?_eq_getElem h]
  | false => simp [Arg.get,Arg.expr,eval]

theorem Arg.lt (p : ℕ) (hp : 0<p) (xs : List ℕ) (hs : ∀ x∈xs,x<p) (a : Arg) : a.get p xs<p := by
  obtain ⟨b,i⟩ := a
  cases b with
  | false => exact Nat.mod_lt _ hp
  | true =>
    change xs[i]?.getD 0 < p
    cases h : xs[i]? with
    | none => exact hp
    | some x => exact hs x (List.mem_of_getElem? h)

abbrev Op := Fin 4
def Op.plus : Op := 0
def Op.minus : Op := 1
def Op.times : Op := 2
def Op.fermat : Op := 3
def Op.get (op : Op) (p a b : ℕ) :=
  match op.val with
  | 0 => (a+b)%p
  | 1 => DLog.ECParams.subm p a b
  | 2 => a*b%p
  | _ => DLog.ECParams.invm p a
theorem Op.lt (op : Op) (p a b : ℕ) (hp : 0<p) : op.get p a b<p := by
  fin_cases op <;> simp only [Op.get,DLog.ECParams.subm,DLog.ECParams.invm,DLog.powMod_eq] <;> exact Nat.mod_lt _ hp

noncomputable def pad (p : ℕ) (d : Bool) : Stage :=
  ⟨AdditivePad.machine p d,_,AdditivePad.cost p d⟩
noncomputable def Op.stage (p : ℕ) (op : Op) : Stage := match op.val with
  | 0 => pad p false
  | 1 => pad p true
  | 2 => LogFieldShift.power (W p) 1
  | _ => LogFieldShift.power (W p) (W p)
def Op.arg (p : ℕ) (a b : Expr) (op : Op) : Expr := match op.val with
  | 0 | 1 => .cat b a
  | 2 => tuple [.literal (word p p),a,b,.literal (toBits 1 1)]
  | _ => tuple [.literal (word p p),.literal (word p 1),a,.literal (word p (p-2))]

@[simp] theorem Arg.get_r (p i : ℕ) (xs : List ℕ) : (Arg.r i).get p xs=xs[i]?.getD 0 := rfl
@[simp] theorem Arg.get_c (p v : ℕ) (xs : List ℕ) : (Arg.c v).get p xs=v%p := rfl

theorem pow_run (p E a b k : ℕ) (ha : a<p) (hb : b<p) (hk : k<2^E) :
    (LogFieldShift.power (W p) E).M.run (AccumulatorPower.input (W p) E p a b k)=
      PMF.pure (word p (a*b^k%p)) := by
  have hp : p<2^(W p) := (Nat.lt_size_self p).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  rw [LogFieldShift.power,followed _ _ _ _ (AccumulatorPower.run_machine _ _ _ _ _ _ hp ha hb hk),
    unbox,AccumulatorBinding.unbox_run]; rfl

theorem minus_value (p a b : ℕ) (hp : 1<p) (ha : a<p) (hb : b<p) :
    (b*(p-1)+a)%p = DLog.ECParams.subm p a b := by
  rw [DLog.ECParams.subm,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  have hn : (b*(p-1)+a+p)=(a+p-b)+b*p := by
    have h₁ : b*(p-1)+b=b*p := by rw [←Nat.mul_succ,show (p-1).succ=p by omega]
    omega
  have eq := congrArg (·%p) hn
  simpa using eq

theorem Op.run (p : ℕ) (hp : 1<p) (xs : List ℕ) (a b : Arg) (ha : a.OK xs.length) (hb : b.OK xs.length)
    (hs : ∀ x∈xs,x<p) (op : Op) :
    (op.stage p).M.run (eval id (encodeTuple (fields p xs)) (fields p xs) (op.arg p (a.expr p) (b.expr p))) =
      PMF.pure (word p (op.get p (a.get p xs) (b.get p xs))) := by
  let x := a.get p xs
  let y := b.get p xs
  have hx := Arg.lt p (by omega) xs hs a
  have hy := Arg.lt p (by omega) xs hs b
  fin_cases op
  ·
    simp only [Op.arg,Fin.val_mk,eval,Arg.read p xs a ha,Arg.read p xs b hb,Op.stage,pad,Op.get]
    rw [AdditivePad.run_machine _ (by omega) _ _ _ hy hx]
    simp [AdditivePad.multiplier,Nat.mod_eq_of_lt hp,Nat.add_comm]
  ·
    simp only [Op.arg,Fin.val_mk,eval,Arg.read p xs a ha,Arg.read p xs b hb,Op.stage,pad,Op.get]
    rw [AdditivePad.run_machine _ (by omega) _ _ _ hy hx]
    simp [AdditivePad.multiplier,minus_value p _ _ hp hx hy]
  ·
    simp only [Op.arg,Fin.val_mk,eval_tuple,List.map_cons,List.map_nil,eval,List.map_id_fun,id_eq,
      Arg.read p xs a ha,Arg.read p xs b hb,Op.get,Op.stage]
    simpa [AccumulatorPower.input,x,y,AdditivePad.word] using pow_run p 1 x y 1 hx hy (by decide)
  ·
    simp only [Op.arg,Fin.val_mk,eval_tuple,List.map_cons,List.map_nil,eval,List.map_id_fun,id_eq,
      Arg.read p xs a ha,Op.get,Op.stage]
    have hpw : p<2^(W p) := (Nat.lt_size_self p).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    simpa [AccumulatorPower.input,x,AdditivePad.word,DLog.ECParams.invm,DLog.powMod_eq] using pow_run p (W p) 1 x (p-2) hp hx (by omega)

structure Instr where
  op : Op
  a : Arg
  b : Arg
def Instr.OK (i : Instr) (n : ℕ) := i.a.OK n ∧ i.b.OK n
def Instr.value (i : Instr) (p : ℕ) (xs : List ℕ) := i.op.get p (i.a.get p xs) (i.b.get p xs)
def execute (p : ℕ) : List Instr → List ℕ → List ℕ
  | [], xs => xs
  | i::is,xs => execute p is (i.value p xs :: xs)
def Valid : List Instr → ℕ → Prop
  | [], _ => True
  | i::is,n => i.OK n ∧ Valid is (n+1)
noncomputable def compile (p : ℕ) : List Instr → ℕ → Stage
  | [],n => route (sizes p n) .input
  | i::is,n => ShamirRoot.seq (save (sizes p n) (i.op.arg p (i.a.expr p) (i.b.expr p)) (i.op.stage p))
      (compile p is (n+1))

theorem law (p : ℕ) (hp : 1<p) (code : List Instr) (xs : List ℕ)
    (hw : Valid code xs.length) (hs : ∀ x∈xs,x<p) :
    (compile p code xs.length).M.run (encodeTuple (fields p xs)) =
      PMF.pure (encodeTuple (fields p (execute p code xs))) := by
  induction code generalizing xs with
  | nil => exact route_run _ _ _ (lens p xs)
  | cons i is ih =>
    have hz := i.op.run p hp xs i.a i.b hw.1.1 hw.1.2 hs
    rw [compile,followed _ _ _ _ (save_run _ _ _ _ _ (lens p xs) hz)]
    exact ih (i.value p xs :: xs) hw.2 (by
      intro x h; rcases List.mem_cons.mp h with rfl|h
      · exact i.op.lt _ _ _ (by omega)
      · exact hs _ h)

end Foundations.CurveField
