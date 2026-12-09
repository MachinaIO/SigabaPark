import Definitions.Def_Foundations_MerklePuzzle
import CslibFrontier.Probability.Uniform
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic

/-! # Key-label symmetry of the public Merkle-puzzle transcript

In Protocol 10.1 Alice's puzzle keys are independent uniform draws with
replacement. The ideal cipher is a uniform family of block permutations. Fix
the secrets, public shuffle and Bob's slot independently of these two draws.
On success Bob's reply is the label at that slot; on abort the transcript records
that outcome. Relabeling all cipher keys leaves the public transcript unchanged.
-/
namespace Foundations.MerklePuzzleTranscript
open MerklePuzzle

abbrev World (K M I : Type) := (K → Equiv.Perm M) × (I → K)

def rename {K M I : Type} (e : Equiv.Perm K) : Equiv.Perm (World K M I) where
  toFun w := (fun k => w.1 (e.symm k),fun i => e (w.2 i))
  invFun w := (fun k => w.1 (e k),fun i => e.symm (w.2 i))
  left_inv w := by simp
  right_inv w := by simp

def puzzles {K M I : Type} (zero : M) (label secret : I → M) (perm : Equiv.Perm I)
    (w : World K M I) (i : I) := publicPuzzle w.1 zero label secret w.2 perm i

theorem puzzles_rename {K M I : Type} (e : Equiv.Perm K) (zero : M) (label secret : I → M)
    (perm : Equiv.Perm I) (w : World K M I) :
    puzzles zero label secret perm (rename e w) = puzzles zero label secret perm w := by
  funext i; simp [puzzles,publicPuzzle,puzzle,rename]

noncomputable def transcript {K M I : Type} [Fintype K] [DecidableEq M] (zero : M)
    (label secret : I → M) (perm : Equiv.Perm I) (j : I) (w : World K M I) :=
  let pub := puzzles zero label secret perm w
  (pub, (bob w.1 zero (pub j)).map Prod.fst)

theorem bob_rename {K M : Type} [Fintype K] [DecidableEq M] (e : Equiv.Perm K)
    (E : K → Equiv.Perm M) (zero : M) (p : M × M × M) :
    bob (fun k => E (e.symm k)) zero p = bob E zero p := by
  classical
  have he : candidates (fun k => E (e.symm k)) zero p.2.2 =
      (candidates E zero p.2.2).map e.toEmbedding := by
    ext k
    simp [candidates,Finset.mem_map_equiv]
  have single (s : Finset K) (k : K) :
      (s.map e.toEmbedding).val.toList = [k] ↔ s.val.toList = [e.symm k] := by
    rw [Multiset.toList_eq_singleton_iff,Multiset.toList_eq_singleton_iff]
    change Multiset.map e s.val = {k} ↔ _
    constructor
    · intro eq
      have mapped := congrArg (Multiset.map e.symm) eq
      simpa [Multiset.map_map,Function.comp_def] using mapped
    · intro eq; simp [eq]
  unfold bob
  rw [he]
  split
  next k hk => rw [(single _ k).mp hk]
  next hn =>
    split
    next k hk =>
      exact False.elim (hn (e k) ((single _ _).2 (by simpa using hk)))
    next => rfl

theorem transcript_rename {K M I : Type} [Fintype K] [DecidableEq M] (e : Equiv.Perm K)
    (zero : M) (label secret : I → M) (perm : Equiv.Perm I) (j : I) (w : World K M I) :
    transcript zero label secret perm j (rename e w) = transcript zero label secret perm j w := by
  unfold transcript
  rw [puzzles_rename]; simp [rename,bob_rename]

end Foundations.MerklePuzzleTranscript
