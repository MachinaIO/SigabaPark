import Definitions.Def_Foundations_OPRFOneMoreCacheTapes

/-! # First-hash challenge ordinal invariant
The one-more reduction appends challenges in issuance order while its native
lookup tape prepends new entries. Each private entry carries the original
zero-based ordinal alongside the group word. The invariant includes cache
misses, so a receiver can repeat or interleave first and second hash requests. -/
namespace Foundations.OPRFOneMoreFirstCache
open SigabaNeo Cslib ROM OPRFOneMoreClient OPRFOneMoreCacheTapes FSCacheTape
variable {G Y : Type} [DecidableEq G]

def Represents (code : G ↪ Word) (T : ROM.Table) (s : Cache Word G Y) :=
  ∀ x, T.lookup x=(s.first.lookup x).map (fun g => groupEntry code ((inputs s).idxOf x) g)

theorem empty (code : G ↪ Word) : Represents code [] ({} : Cache Word G Y) := fun _ => rfl

theorem extend (code : G ↪ Word) (T : ROM.Table) (s : Cache Word G Y) (x : Word) (v : G)
    (rep : Represents code T s) (fresh : s.first.lookup x=none) :
    Represents code ((x,groupEntry code s.first.length v)::T) (putFirst s x v) := by
  have miss : x ∉ inputs s := by
    intro h
    have hm := List.mem_map.mp h
    obtain ⟨⟨a,b⟩,ha,eq⟩ := hm
    dsimp at eq;subst a
    have notIn := List.lookup_eq_none_iff.mp fresh
    simpa using notIn (x,b) ha
  intro y
  have lst : inputs (putFirst s x v)=inputs s++[x] := by simp [inputs,putFirst]
  rw [lst]
  by_cases eq : y=x
  · subst y
    rw [List.idxOf_append_of_notMem miss]
    simp [putFirst,List.lookup_append,fresh,inputs,List.lookup]
  · have neq : (y==x)=false := beq_eq_false_iff_ne.mpr eq
    simp only [List.lookup_cons,neq,cond_false,lst,putFirst,List.lookup_append]
    cases hit : s.first.lookup y with
    | none => simpa [hit,List.lookup,neq] using rep y
    | some g =>
      have hy : y∈inputs s := by
        obtain ⟨pre,post,e,_⟩ := List.lookup_eq_some_iff.mp hit
        simp [inputs,e]
      simpa [hit,List.idxOf_append_of_mem hy] using rep y

theorem lookup_ord (code : G ↪ Word) (T : ROM.Table) (s : Cache Word G Y) (rep : Represents code T s)
    (x : Word) (m n : ℕ) (hm : T.length≤m) (hx : x.length≤n) (ht : (wire T).length≤n) :
    (probe m n).run (encodeTuple [x,wire T]) = PMF.pure (Cascade.RedLookup.resultWord
      ((s.first.lookup x).map fun g => (false,groupEntry code ((inputs s).idxOf x) g))) := by
  rw [probe_law m n T x hm hx ht,rep x,Option.map_map]
  rfl

theorem allocation (code : G ↪ Word) (T : ROM.Table) (s : Cache Word G Y) (rep : Represents code T s)
    (x : Word) (v : G) (fresh : s.first.lookup x=none) (m n : ℕ)
    (hm : T.length≤m) (hx : x.length≤n) (hw : (groupEntry code s.first.length v).length≤n)
    (ht : (wire T).length≤n) :
    let cell := groupEntry code s.first.length v
    (given m n).run (encodeTuple [x,wire T,cell]) = PMF.pure (encodeTuple [cell,wire ((x,cell)::T)]) ∧
      Represents code ((x,cell)::T) (putFirst s x v) := by
  exact ⟨install_first code m n T x s.first.length v (by rw [rep x,fresh];simp) hm hx hw ht,
    extend code T s x v rep fresh⟩

end Foundations.OPRFOneMoreFirstCache
