import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

/-! # Merkle puzzles in the ideal-permutation interface

Boneh–Shoup v0.6, Protocol 10.1, pp. 418–419. The three ciphertexts are in
the book's order. The permutation maps public slots to Alice's private indices.
The candidate set describes Bob's exhaustive queries, including his uniqueness check.
The result below is pointwise, hence also holds under independent uniform sampling.
-/ 

namespace Foundations.MerklePuzzle

variable {K M I : Type} [Fintype K] [DecidableEq M]

def puzzle (E : K → Equiv.Perm M) (zero label secret : M) (key : K) : M × M × M :=
  (E key secret, E key label, E key zero)

def candidates (E : K → Equiv.Perm M) (zero marker : M) : Finset K :=
  Finset.univ.filter fun k => (E k).symm marker = zero

def publicPuzzle (E : K → Equiv.Perm M) (zero : M) (label secret : I → M)
    (key : I → K) (perm : Equiv.Perm I) (j : I) :=
  puzzle E zero (label (perm j)) (secret (perm j)) (key (perm j))

noncomputable def bob (E : K → Equiv.Perm M) (zero : M) (p : M × M × M) : Option (M × M) :=
  match (candidates E zero p.2.2).val.toList with
  | [k] => some ((E k).symm p.2.1, (E k).symm p.1)
  | _ => none

end Foundations.MerklePuzzle

namespace Foundations.MerklePuzzle

/-- An ideal hidden-cell experiment. The oracle reports whether a queried
(slot,key) equals the hidden pair. A deterministic strategy chooses queries
from its past replies; its coins may be fixed independently before play. -/
def hit {A : Type} [DecidableEq A] (ask : List Bool → A) (target : A) :
    ℕ → List Bool → Bool
  | 0, _ => false
  | q+1, h => if ask h = target then true else hit ask target q (false::h)

def misses {A : Type} (ask : List Bool → A) : ℕ → List Bool → List A
  | 0, _ => []
  | q+1, h => ask h :: misses ask q (false::h)

theorem hit_iff {A : Type} [DecidableEq A] (ask : List Bool → A) (target : A)
    (q : ℕ) (h : List Bool) : hit ask target q h = true ↔ target ∈ misses ask q h := by
  induction q generalizing h with
  | zero => simp [hit,misses]
  | succ q ih =>
    by_cases eq : ask h = target
    · simp [hit,misses,eq]
    · simp [hit,misses,eq,Ne.symm eq,ih]

theorem misses_length {A : Type} (ask : List Bool → A) (q : ℕ) (h : List Bool) :
    (misses ask q h).length = q := by
  induction q generalizing h <;> simp [misses, *]

end Foundations.MerklePuzzle

namespace Foundations.MerklePuzzle
variable {K M I : Type} [Fintype K] [DecidableEq M]

/-- Each request records the actual key and block passed to the cipher. -/
def aliceQueries (zero : M) (label secret : I → M) (key : I → K) (perm : Equiv.Perm I)
    (slots : List I) : List (K × M) :=
  slots.flatMap (fun j => let i := perm j
                          [(key i,secret i),(key i,label i),(key i,zero)])

/-- Decryption requests for the uniqueness test on a public puzzle, followed
by the two payload requests only on the successful branch. -/
noncomputable def bobQueries (E : K → Equiv.Perm M) (zero : M) (p : M × M × M) : List (K × M) :=
  (Finset.univ (α := K)).toList.map (fun k => (k,p.2.2)) ++
    match (candidates E zero p.2.2).val.toList with
    | [k] => [(k,p.2.1),(k,p.1)]
    | _ => []

end Foundations.MerklePuzzle
