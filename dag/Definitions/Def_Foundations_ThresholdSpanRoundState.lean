import Definitions.Def_Foundations_ThresholdSpanBufferTape

/-! The forward countdown and padded buffers have fixed capacity. Two
microsteps per iteration perform exactly one complete elimination sweep
and one complete reverse substitution sweep. -/
namespace Foundations.ThresholdSpanRoundState
open ThresholdSpanEliminate ThresholdSpanBufferTape ThresholdSpanPaddedRounds
open PrimeShamirTapeSchemes (pack)
open SigabaNeo Cslib CurveField
variable {q m n : ℕ} [Fact q.Prime]
structure State (q m n : ℕ) where
  live : Rows q m n
  history : Rows q m n
  ok : Bool
  x : Fin n → ZMod q

def fwd (s : State q m n) : State q m n :=
  {s with live := fun i => eliminate (s.live 0) (shift s.live i),history := push (s.live 0) s.history}
def rev (s : State q m n) : State q m n :=
  {s with
    history := shift s.history
    ok := ThresholdSpanDynamicRestore.resultFlag (s.history 0) s.ok
    x := ThresholdSpanDynamicRestore.resultVec (s.history 0) s.x}
def tick : ℕ × State q m n → ℕ × State q m n
  | (0,s) => (0,rev s)
  | (k+1,s) => (k,fwd s)
def seed (a : Rows q m n) : State q m n := ⟨a,fun _ => zeroRow,true,fun _ => 0⟩
def ans (s : State q m n) := if s.ok then some s.x else none
def forwardView (s : State q m n) := (List.ofFn s.live,List.ofFn s.history)
def reverseView (s : State q m n) := (List.ofFn s.history,ans s)
theorem ofFn_shift (a : Rows q m n) : List.ofFn (shift a)=(List.ofFn (fun i => a i.succ))++[zeroRow] := by
  rw [List.ofFn_succ_last];simp [shift]
theorem ofFn_push (r : Row (ZMod q) n) (a : Rows q m n) :
    List.ofFn (push r a)=(r::List.ofFn a).take (m+1) := by
  rw [List.ofFn_succ]
  conv_rhs => rw [List.ofFn_succ_last]
  simp [push,List.take_append]
theorem fv (s : State q m n) : forwardView (fwd s)=ThresholdSpanPaddedRounds.forward (forwardView s) := by
  have hh := ofFn_push (s.live 0) s.history
  simp only [forwardView,fwd]
  rw [show (List.ofFn fun i => eliminate (s.live 0) (shift s.live i))=(List.ofFn (shift s.live)).map (eliminate (s.live 0)) by simp [List.map_ofFn,Function.comp_def]]
  rw [ofFn_shift,List.map_append]
  conv_rhs => rw [List.ofFn_succ (f:=s.live)]
  simp only [ThresholdSpanPaddedRounds.forward,eliminate_zero,hh,List.map_ofFn,List.map_cons,List.map_nil,List.length_ofFn]
theorem bv (s : State q m n) : reverseView (rev s)=ThresholdSpanPaddedRounds.backward (reverseView s) := by
  simp only [reverseView,rev,ofFn_shift]
  conv_rhs => rw [List.ofFn_succ (f:=s.history)]
  simp only [ThresholdSpanPaddedRounds.backward,ans,ThresholdSpanDynamicRestore.resultFlag,
    ThresholdSpanDynamicRestore.resultVec,unwind]
  rcases Option.eq_none_or_eq_some (pivot (s.history 0)) with h|⟨j,h⟩ <;>
    by_cases b : s.ok=true <;> by_cases z : (s.history 0).2=0 <;> simp [h,b,z]
theorem fiter (k : ℕ) (s : State q m n) :
    forwardView ((fwd^[k]) s)=(ThresholdSpanPaddedRounds.forward^[k]) (forwardView s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply,ih,fv]
theorem riter (k : ℕ) (s : State q m n) :
    reverseView ((rev^[k]) s)=(ThresholdSpanPaddedRounds.backward^[k]) (reverseView s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply,ih,bv]
theorem ans_forward (k : ℕ) (s : State q m n) : ans ((fwd^[k]) s)=ans s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply,ih];rfl
theorem sweeps (a : Rows q m n) : ans ((rev^[m+1]) ((fwd^[m+1]) (seed a)))=solve (List.ofFn a) := by
  have r := ThresholdSpanPaddedRounds.rounds (List.ofFn a) []
  simp only [List.length_ofFn,List.length_nil,Nat.add_zero,List.replicate_zero,List.append_nil,List.nil_append,List.foldl_nil] at r
  have h := fiter (m+1) (seed a)
  have hr := congrArg Prod.snd (riter (m+1) ((fwd^[m+1]) (seed a)))
  change ans _=_ at hr
  rw [hr]
  apply Eq.trans _ r
  congr 2
  apply Prod.ext
  · simpa only [reverseView,forwardView,seed,List.ofFn_const,Prod.snd] using congrArg Prod.snd h
  · exact ans_forward _ _
theorem ticks (k : ℕ) (s : State q m n) : (tick^[k]) (k,s)=(0,(fwd^[k]) s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply,Function.iterate_succ_apply];exact ih (fwd s)
theorem ticks_zero (k : ℕ) (s : State q m n) : (tick^[k]) (0,s)=(0,(rev^[k]) s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply,Function.iterate_succ_apply];exact ih (rev s)
theorem paired (a : Rows q m n) :
    ans (((tick^[2])^[m+1] <| (m+1,seed a)).2)=solve (List.ofFn a) := by
  rw [←Function.iterate_mul, two_mul,Function.iterate_add_apply,ticks,ticks_zero,sweeps]
end Foundations.ThresholdSpanRoundState
