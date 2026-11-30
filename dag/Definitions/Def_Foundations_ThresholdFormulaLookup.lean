import Definitions.Def_Foundations_ThresholdFormulaPath
import Definitions.Def_Foundations_SessionSplice

/-! The public leaf path determines a list of gate-address tests. Input
addresses are framed lists of unary child indices with an exponent field.
Only ancestors of the leaf contribute candidates. -/
namespace Foundations.ThresholdFormulaLookup
open SigabaNeo SigabaNeo.Tape Prog Cslib Turing GlueP GGMHM SigabaNeo.Lattices.Algo
open ThresholdFormulaPath
abbrev Word := List Bool
abbrev Table := List (Word × Word)

def token (p : List ℕ) (e : ℕ) := encodeTuple ((e::p).map (fun i => List.replicate i true))
theorem token_inj {p s : List ℕ} {e t : ℕ} : token p e=token s t ↔ e=t ∧ p=s := by
  constructor
  · intro h
    have eq := congrArg (List.map List.length) (encodeTuple_injective h)
    simpa [List.map_map,Function.comp_def] using eq
  · rintro ⟨rfl,rfl⟩;rfl

def powerWord (w q i e : ℕ) := toBits w (((i+1)^e)%q)

def table (w q E : ℕ) (path : List ℕ) : List ℕ → Table
  | [] => []
  | i::is => ((List.range E).map fun t => (token path (t+1),powerWord w q i (t+1))) ++
      table w q E (path++[i]) is

def lookup (key deflt : Word) : Table → Word
  | [] => deflt
  | (x,v)::xs => if key=x then v else lookup key deflt xs

theorem lookup_append (x a : Word) (p r : Table) :
    lookup x a (p++r)=lookup x (lookup x a r) p := by
  induction p with
  | nil => rfl
  | cons j p ih => simp [lookup,ih]

theorem slice (w q i e : ℕ) (p s : List ℕ) (a : Word) (es : List ℕ) :
    lookup (token s e) a (es.map fun t => (token p (t+1),powerWord w q i (t+1))) =
      if s=p ∧ e ∈ es.map (·+1) then powerWord w q i e else a := by
  induction es with
  | nil => simp [lookup]
  | cons t ts ih =>
    by_cases h : e=t+1 ∧ s=p
    · obtain ⟨rfl,rfl⟩ := h; simp [lookup]
    · simp only [List.map_cons,lookup,token_inj,if_neg h,ih,List.mem_cons]
      grind

theorem miss (w q E e : ℕ) (p s : List ℕ) (xs : List ℕ) (a : Word) (h : ¬p <+: s) :
    lookup (token s e) a (table w q E p xs)=a := by
  induction xs generalizing p with
  | nil => rfl
  | cons i xs ih =>
    have ne : s≠p := by rintro rfl; exact h ⟨[], by simp⟩
    simp only [table,lookup_append,slice,ne,false_and,ite_false]
    apply ih
    exact fun hp => h ((List.prefix_append ..).trans hp)

theorem hit {q : ℕ} [Fact q.Prime] (w E e : ℕ) (he : e ∈ (List.range E).map (·+1))
    (xs ys p : List ℕ) :
    lookup (token (p++ys) e) (toBits w 0) (table w q E p xs) =
      toBits w (ThresholdFormulaPath.read (q := q) e xs ys).val := by
  induction xs generalizing ys p with
  | nil => simp [table,lookup,ThresholdFormulaPath.read]
  | cons i xs ih =>
    rw [table,lookup_append,slice]
    cases ys with
    | nil =>
      simp only [List.append_nil,eq_self,and_self,he,and_true,ite_true,ThresholdFormulaPath.read,powerWord]
      rw [← Nat.cast_pow,ZMod.val_natCast]
    | cons j js =>
      have ne : p++j::js ≠ p := by intro h; have := congrArg List.length h; simp at this
      simp only [ne,false_and,if_false,ThresholdFormulaPath.read]
      by_cases h : i=j
      · subst j; simpa [List.append_assoc] using ih js (p++[i])
      · rw [if_neg h,miss]; simp
        rintro ⟨tail,ht⟩
        have ht' : i::tail=j::js := by simpa [List.append_assoc] using ht
        exact h (List.cons.inj ht').1

end Foundations.ThresholdFormulaLookup
