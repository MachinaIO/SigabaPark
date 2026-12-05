import Definitions.Def_Foundations_BlockCipher

/-! The call-count model charges each evaluation of a supplied permutation or its inverse once. -/
namespace Foundations.PermutationJoin
open SigabaNeo
abbrev Key (k : ℕ) := Fin (2^k)
abbrev Block (n : ℕ) := Fin n → Bool

def requests (k Q : ℕ) := List.ofFn fun a : Key k => (a,List.ofFn fun i : Fin Q => (a,i))

def samples {k n Q : ℕ} (F : Key k → BlockCipher.Perms n) (x y : Fin Q → Block n) (inv : Bool) :=
  (requests k Q).map fun r => (r.1,r.2.map fun (a,i) => if inv then (F a).symm (y i) else F a (x i))

def lookup {K X : Type} [DecidableEq X] (rows : List (K × X)) (z : X) :=
  (rows.find? fun r => decide (r.2=z)).map Prod.fst

def join {K X : Type} [DecidableEq X] (rows : List (K × X)) (targets : List (K × X)) : Option (K × K) :=
  match targets with
  | [] => none
  | (b,z)::rs => match lookup rows z with
    | none => join rows rs
    | some a => some (a,b)

theorem lookup_spec {K X : Type} [DecidableEq X] (rows : List (K × X)) (z : X) :
    (∀ a,lookup rows z=some a → (a,z)∈rows) ∧ ((lookup rows z).isSome ↔ ∃ a,(a,z)∈rows) := by
  induction rows with
  | nil => simp [lookup]
  | cons r rs ih =>
    rcases r with ⟨b,w⟩
    by_cases e : w=z
    · subst w;simp [lookup,List.find?_cons]
    · simp only [lookup,List.find?_cons,e,decide_false] at ih ⊢
      constructor
      · intro a h;exact List.mem_cons_of_mem _ (ih.1 a h)
      · rw [ih.2];simp [Ne.symm e]

theorem join_spec {K X : Type} [DecidableEq X] (rows targets : List (K × X)) :
    (∀ a b,join rows targets=some (a,b) → ∃ z,(a,z)∈rows ∧ (b,z)∈targets) ∧
    ((join rows targets).isSome ↔ ∃ a b z,(a,z)∈rows ∧ (b,z)∈targets) := by
  induction targets with
  | nil => simp [join]
  | cons r rs ih =>
    rcases r with ⟨b,z⟩
    cases hv : lookup rows z with
    | none =>
      have no : ¬∃ a,(a,z)∈rows := by rw [← (lookup_spec rows z).2,hv];simp
      simp only [join,hv]
      constructor
      · intro a b' h;obtain ⟨w,ha,hb⟩ := ih.1 a b' h;exact ⟨w,ha,List.mem_cons_of_mem _ hb⟩
      · rw [ih.2];constructor
        · rintro ⟨a,b',w,ha,hb⟩;exact ⟨a,b',w,ha,List.mem_cons_of_mem _ hb⟩
        · rintro ⟨a,b',w,ha,hb⟩;rcases List.mem_cons.mp hb with e|ht
          · cases e;exact (no ⟨a,ha⟩).elim
          · exact ⟨a,b',w,ha,ht⟩
    | some a =>
      have ha := (lookup_spec rows z).1 a hv
      simp only [join,hv,Option.some.injEq,Prod.mk.injEq,Option.isSome_some,true_iff]
      exact ⟨by rintro _ _ ⟨rfl,rfl⟩;exact ⟨z,ha,List.mem_cons_self ..⟩,a,b,z,ha,List.mem_cons_self ..⟩

def solve {k n Q : ℕ} (F : Key k → BlockCipher.Perms n) (x y : Fin Q → Block n) :=
  join (samples F x y false) (samples F x y true)

def calls (k Q : ℕ) := (requests k Q).flatMap Prod.snd

theorem certified (k n Q : ℕ) (F : Key k → BlockCipher.Perms n) (x y : Fin Q → Block n)
    (valid : ∃ a b,∀ i,F b (F a (x i))=y i) :
    (calls k Q).length+(calls k Q).length=2*Q*2^k ∧
    ∃ a b,solve F x y=some (a,b) ∧ ∀ i,F b (F a (x i))=y i := by
  have l : (calls k Q).length=2^k*Q := by simp [calls,requests,List.flatMap_def,List.length_flatten,List.map_ofFn,Function.comp_def,List.ofFn_const,List.sum_replicate,nsmul_eq_mul]
  refine ⟨by rw [l];ring,?_⟩
  have spec := join_spec (samples F x y false) (samples F x y true)
  have row (d : Bool) (a : Key k) (z : List (Block n)) :
      (a,z)∈samples F x y d ↔ (List.ofFn fun i => if d then (F a).symm (y i) else F a (x i))=z := by
    simp [samples,requests,List.mem_ofFn,List.map_ofFn,Function.comp_def]
  obtain ⟨u,v,hv⟩ := valid
  have existsRow : (solve F x y).isSome := by
    apply spec.2.mpr
    refine ⟨u,v,_,(row false u _).mpr rfl,(row true v _).mpr ?_⟩
    congr 1;funext i;simp [←hv i]
  obtain ⟨⟨a,b⟩,h⟩ := Option.isSome_iff_exists.mp existsRow
  obtain ⟨z,ha,hb⟩ := spec.1 a b h
  have eq := ((row false a z).mp ha).trans ((row true b z).mp hb).symm
  simp only [Bool.false_eq_true,ite_false,ite_true,List.ofFn_inj] at eq
  exact ⟨a,b,h,fun i => (F b).apply_eq_iff_eq_symm_apply.mpr (congrFun eq i)⟩
end Foundations.PermutationJoin
