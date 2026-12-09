import Definitions.Def_Foundations_ThresholdFormulaImage

/-! Serialized leaf and gate addresses for a formula-independent image
machine. Powers for child indices below A and exponents up to E are public
field arithmetic constants. The table size is A times E. -/
namespace Foundations.ThresholdRuntimePath
open SigabaNeo SigabaNeo.Tape Prog Cslib Turing GlueP GGMHM ElGamalM SigabaNeo.Lattices.Algo
open ThresholdFormulaLookup ThresholdFormulaPath

def digit (i : ℕ) := List.replicate i true
def path (xs : List ℕ) := encodeTuple (xs.map digit)
def scalar (w q E : ℕ) (is : List ℕ) : Table :=
  is.flatMap (fun i => (List.range E).map fun z => (token [i] (z+1),powerWord w q i (z+1)))

theorem scalar_law (w q E i e : ℕ) (he : e∈(List.range E).map (·+1)) (is : List ℕ) (a : Word) :
    lookup (token [i] e) a (scalar w q E is)=if i∈is then powerWord w q i e else a := by
  induction is with
  | nil => simp [scalar,lookup]
  | cons j js ih =>
    change lookup _ _ (_ ++ scalar w q E js)=_
    rw [lookup_append,slice,ih]
    by_cases h : i=j <;> simp_all

theorem path_inj {p s : List ℕ} : path p = path s ↔ p=s := by
  constructor
  · intro h; have hh := congrArg (List.map List.length) (encodeTuple_injective h)
    simpa [List.map_map,Function.comp_def,digit] using hh
  · rintro rfl; rfl

theorem path_append (p : List ℕ) (i : ℕ) : path (p++[i])=path p++MultiTapeTM.frame (digit i) := by
  induction p with
  | nil => simp [path,encodeTuple_cons,encodeTuple_nil]
  | cons j js ih => simpa [path,encodeTuple_cons,List.append_assoc] using congrArg (MultiTapeTM.frame (digit j) ++ ·) ih

def visit (w q e : ℕ) (y : List ℕ) : List ℕ → List ℕ → Word → Word
  | _,[],a => a
  | p,i::is,a => visit w q e y (p++[i]) is (if p=y then powerWord w q i e else a)

theorem outside (w q e : ℕ) (y p is : List ℕ) (a : Word) (h : ¬p <+: y) :
    visit w q e y p is a=a := by
  induction is generalizing p a with
  | nil => rfl
  | cons i is ih =>
    have ne : p≠y := by rintro rfl; exact h ⟨[],by simp⟩
    rw [visit,if_neg ne,ih]
    exact fun hp => h ((List.prefix_append ..).trans hp)

theorem agrees {q : ℕ} [Fact q.Prime] (w e : ℕ) (xs ys p : List ℕ) :
    visit w q e (p++ys) p xs (toBits w 0)=toBits w (ThresholdFormulaPath.read (q := q) e xs ys).val := by
  induction xs generalizing ys p with
  | nil => simp [visit,ThresholdFormulaPath.read]
  | cons i xs ih =>
    rw [visit]
    cases ys with
    | nil =>
      rw [List.append_nil,if_pos rfl,outside]
      · change toBits w (((i+1)^e)%q)=toBits w ((((i+1 : ℕ) : ZMod q)^e).val)
        rw [← Nat.cast_pow,ZMod.val_natCast]
      · rintro ⟨t,ht⟩;have hh := congrArg List.length ht;simp at hh
    | cons j js =>
      have ne : p≠p++j::js := by intro eq; have hh := congrArg List.length eq;simp at hh
      rw [if_neg ne,ThresholdFormulaPath.read]
      by_cases h : i=j
      · subst j; simpa [List.append_assoc] using ih js (p++[i])
      · rw [if_neg h,outside];simp
        rintro ⟨t,ht⟩
        have eq : i::t=j::js := by simpa [List.append_assoc] using ht
        exact h (List.cons.inj eq).1

end Foundations.ThresholdRuntimePath
