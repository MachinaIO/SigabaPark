import Definitions.Def_Foundations_ParallelLiveOffset
import Definitions.Def_Foundations_ThresholdSpanMatrixPass

/-! A clocked multiply-add loop reads three packed runtime vectors. Its output
is packed for the next field operation, including a dot-product sum. -/
namespace Foundations.ThresholdSpanPackedAffine
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSAHashStages RSAHashWires ShamirRoot
open PrimeShamirTapeSchemes (pack)
open ThresholdSpanMatrixPass (get)
variable {q n : ℕ} [Fact q.Prime]
def catAll (xs : List Expr) := xs.foldr Expr.cat (.literal [])
def job (b : ℕ) (i : Fin n) : Expr := .cat (.cat (get b 0 i) (get b 1 i)) (get b 2 i)
noncomputable def joiner (b n : ℕ) := route (List.replicate n b) (catAll (List.ofFn (fun i : Fin n => .reg i.val)))
noncomputable def machine (q b n : ℕ) :=
  let prep := route [b*n,b*n,b*n] (tuple (List.ofFn (job (n:=n) b)))
  prep.M.andThenLin (GenericThresholdSig.MapTape.applyAll (ParallelLiveOffset.machine b q (3*b))
    (joiner b n).M (n*(2*(3*b)+1)) n)

theorem cat_eval (u : List Bool) (ws : List (List Bool)) (xs : List Expr) :
    eval id u ws (catAll xs)=(xs.map (eval id u ws)).flatten := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact congrArg (eval id u ws a ++ ·) ih

theorem join_run (b : ℕ) (z : Fin n → ZMod q) : (joiner b n).M.run (encodeTuple (List.ofFn (fun j => toBits b (z j).val)))=PMF.pure (pack b z) := by
  let ws := List.ofFn (fun j => toBits b (z j).val)
  rw [joiner,route_run _ _ ws (by simp [ws,List.map_ofFn,Function.comp_def,List.ofFn_const]),cat_eval,List.map_ofFn]
  apply congrArg PMF.pure
  unfold pack
  congr 1
  apply congrArg List.ofFn
  funext j
  simp [ws,eval]

theorem run (b : ℕ) (hb : 2*q≤2^b) (a y c : Fin n → ZMod q) :
    (machine q b n).run (encodeTuple [pack b a,pack b y,pack b c])=PMF.pure (pack b (fun i => y i+a i*c i)) := by
  let fs := [pack b a,pack b y,pack b c]
  let jobAt := fun i => toBits b (a i).val++toBits b (y i).val++toBits b (c i).val
  let xs := List.ofFn jobAt
  have r := route_run [b*n,b*n,b*n] (tuple (List.ofFn (job (n:=n) b))) fs (by simp [fs])
  simp only [eval_tuple,List.map_ofFn,Function.comp_def,job,ThresholdSpanMatrixPass.get,fs,eval,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some,ThresholdGSFlatVector.slice] at r
  have fits : (encodeTuple xs).length≤n*(2*(3*b)+1) := by
    apply GenericThresholdDec.tuple_bound _ _ _ (by simp [xs])
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    simp [jobAt];omega
  have lex : q<2^b := by have := Fact.out (p:=q.Prime);have := Nat.Prime.pos this;omega
  have bw : 0<b := by
    by_contra! z
    have : b=0 := by omega
    subst b
    simp at hb
    have := (Fact.out (p:=q.Prime)).two_le
    omega
  have one (i : Fin n) : (ParallelLiveOffset.machine b q (3*b)).run (jobAt i)=PMF.pure (toBits b (y i+a i*c i).val) := by
    rw [ParallelLiveOffset.eval _ _ _ _ (by simp [jobAt];omega),ParallelLiveOffset.canonical _ _ _ _ _ (length_toBits ..)
      (length_toBits ..) bw hb lex (by rw [ModArith.toBits_lt_val ((a i).val_lt.trans lex)];exact (a i).val_lt)
      (by rw [ModArith.toBits_lt_val ((y i).val_lt.trans lex)];exact (y i).val_lt)]
    simp only [ModArith.toBits_lt_val ((a i).val_lt.trans lex),ModArith.toBits_lt_val ((y i).val_lt.trans lex),
      ModArith.toBits_lt_val ((c i).val_lt.trans lex),ZMod.val_add,ZMod.val_mul,Nat.add_mod_mod]
  let zs := List.ofFn (fun i => toBits b (y i+a i*c i).val)
  have all : xs.map (ParallelLiveOffset.machine b q (3*b)).run=zs.map PMF.pure := by simp [xs,zs,List.map_ofFn,Function.comp_def,one]
  have loop := GenericThresholdSig.MapTape.applyAll_run (ParallelLiveOffset.machine b q (3*b)) (joiner b n).M xs _ fits
  rw [show xs.length=n from List.length_ofFn,all,GenericThresholdDec.seq_pure,PMF.pure_bind] at loop
  rw [machine,Machine.run_andThenLin,r,PMF.pure_bind]
  exact loop.trans (join_run b _)

noncomputable def dot (q b n : ℕ) [Fact q.Prime] :=
  (machine q b n).andThenLin (ThresholdGSFlatVector.dots b (fun (_ : Fin 1) (_ : Fin n) => (1 : ZMod q))).M

theorem dot_run (b : ℕ) (hb : 2*q≤2^b) (a c : Fin n → ZMod q) :
    (dot q b n).run (encodeTuple [pack b a,pack b (fun _ : Fin n => (0 : ZMod q)),pack b c]) =
      PMF.pure (toBits b (ThresholdSpanEliminate.dot a c).val) := by
  rw [dot,Machine.run_andThenLin,run b hb,PMF.pure_bind,ThresholdGSFlatVector.dot_run b hb]
  simp [pack,ThresholdSpanEliminate.dot,List.ofFn_succ]
end Foundations.ThresholdSpanPackedAffine
