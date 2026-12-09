import Definitions.Def_Foundations_ThresholdRuntimeScan

/-! A fixed machine for every formula at the same depth and arity bounds.
Both leaf and gate addresses and the gate exponent are supplied at run time.
A sequence of address pairs requests a matrix in any order, including the
full row-major matrix. The input contains no field coefficients. -/
namespace Foundations.ThresholdRuntimeMatrix
open SigabaNeo SigabaNeo.Tape Prog Cslib Turing GlueP GGMHM ElGamalM SigabaNeo.Lattices.Algo
open ThresholdRuntimePath ThresholdFormulaLookup ThresholdRuntimeScan
open ThresholdFormulaMatrix ThresholdFormulaSharing ThresholdFormulaPath
abbrev Word := List Bool

structure Request where
  xs : List ℕ
  ys : List ℕ
  e : ℕ

def serial (r : Request) := MultiTapeTM.frame (path r.ys) ++ MultiTapeTM.frame (MultiTapeTM.frame (digit r.e)) ++ path r.xs

def valid (d A E K : ℕ) (r : Request) := r.xs.length=d ∧ (∀ i∈r.xs,i<A) ∧
  r.e∈(List.range E).map (·+1) ∧ (path r.ys).length≤K ∧ (MultiTapeTM.frame (digit r.e)).length≤K

def start (K w : ℕ) : Prog 42 :=
  .prim (.clear 5) ⨾ .prim (.clear 6) ⨾ .prim (.clear 7) ⨾ putW 4 (toBits w 0) ⨾
    rdN 5 0 2 (K+1) ⨾ rdN 6 0 2 (K+1)

theorem start_law (K w : ℕ) (y e rest a b c z o : Word) (hy : y.length≤K) (he : e.length≤K) :
    run (start K w) (store (MultiTapeTM.frame y++(MultiTapeTM.frame e++rest)) a b c z o)=
      store rest y e [] (toBits w 0) o := by
  simp only [start,run_seq,run_prim,Prim.apply,run_putW]
  rw [run_rdN (o:=5) (x:=0) (d:=2) (by decide) (by decide) (by decide) y (MultiTapeTM.frame e++rest) _ _ (by simp [store]) (by simp [store]) (by omega),
    run_rdN (o:=6) (x:=0) (d:=2) (by decide) (by decide) (by decide) e rest _ _ (by simp) (by simp [store]) (by omega)]
  funext j;fin_cases j <;> simp [store]

def code (w q d A E K : ℕ) : ℕ → Prog 42
  | 0 => nop 41
  | n+1 => start K w ⨾ slots w q A E d ⨾ mvL 41 4 w ⨾ code w q d A E K n

variable {q : ℕ} [Fact q.Prime]

def result (q w : ℕ) [Fact q.Prime] (r : Request) := toBits w (ThresholdFormulaPath.read (q := q) r.e r.xs r.ys).val

theorem law_code (w d A E K : ℕ) (rs : List Request) (h : ∀ r∈rs,valid d A E K r)
    (a b c z o : Word) :
    run (code w q d A E K rs.length) (store (rs.flatMap serial) a b c z o) 41=
      o++rs.flatMap (result q w) := by
  induction rs generalizing a b c z o with
  | nil => simp [code,run_nop,store]
  | cons r rs ih =>
    obtain ⟨hl,hi,he,hy,hb⟩ := h r (by simp)
    simp only [List.length_cons,code,run_seq,List.flatMap_cons,serial,List.append_assoc]
    rw [start_law _ _ _ _ _ _ _ _ _ _ hy hb,show slots w q A E d=slots w q A E r.xs.length by rw [hl]]
    have hh := many w q A E r.e he r.xs hi [] r.ys (rs.flatMap serial) (toBits w 0) o
    simp only [show path []=[] by rfl,List.nil_append] at hh
    rw [hh]
    have heq := agrees (q := q) w r.e r.xs r.ys []
    simp only [List.nil_append] at heq
    rw [heq]
    let a' := path r.ys
    let b' := MultiTapeTM.frame (digit r.e)
    let c' := path r.xs
    have flush : run (mvL 41 4 w) (store (rs.flatMap serial) a' b' c' (result q w r) o) =
        store (rs.flatMap serial) a' b' c' [] (o++result q w r) := by
      rw [run_mvL (by decide : (41:Fin 42)≠4)]
      funext j;fin_cases j <;> simp [store,result]
    change run (code w q d A E K rs.length) (run (mvL 41 4 w) (store (rs.flatMap serial) a' b' c' (result q w r) o)) 41=_
    rw [flush,ih (fun r hr => h r (by simp [hr]))]
    simp [List.append_assoc]

end Foundations.ThresholdRuntimeMatrix
