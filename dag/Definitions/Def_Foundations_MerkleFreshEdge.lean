import Definitions.Def_Foundations_MerkleIssuedTape
import Definitions.Def_Foundations_RevocationTreeBatch
/-! # Native first-fresh edge selection from a Merkle authentication path
The lookup batch tests internal edges in root-to-leaf order against the
issued table. The scan returns the first fresh certificate, with the leaf
signature as fallback when every internal certificate has been issued. -/
namespace Foundations.MerkleFreshEdge
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM
open Cascade.RedLookup
abbrev W := List Bool

def select (fallback : W) : List (W × W) → W
  | [] => fallback
  | (edge,ans)::r => if hd ans then select fallback r else edge
def scan (B : ℕ) : ℕ → Prog 42
  | 0 => .prim (.copy 41 3)
  | n+1 => .prim (.clear 6) ⨾ .prim (.clear 7) ⨾ rdN 6 1 39 (B+1) ⨾ rdN 7 2 39 (B+1) ⨾
    .ifBit 7 (scan B n) (.prim (.copy 41 6))
theorem shape (B : ℕ) : ∀ n,(scan B n).LoopFree ∧ (scan B n).CoinFree
  | 0 => ⟨trivial,rfl⟩
  | n+1 => by
    have ih:=shape B n
    exact ⟨⟨trivial,trivial,lf_rdN ..,lf_rdN ..,ih.1,trivial⟩,by
      simp [scan,Prog.CoinFree,Prog.coinFreeB] at *;exact ⟨cf_rdN ..,cf_rdN ..,ih.2⟩⟩
theorem scanned (B : ℕ) (f : W) (xs : List (W × W)) (s : Store 42)
    (a : s 1=encodeTuple (xs.map Prod.fst)) (b : s 2=encodeTuple (xs.map Prod.snd)) (c : s 3=f)
    (tmp : s 39=[]) (fit : ∀ z∈xs,z.1.length≤B ∧ z.2.length≤B) :
    run (scan B xs.length) s 41=select f xs := by
  induction xs generalizing s with
  | nil => simpa [scan,select,run_prim,Prim.apply] using c
  | cons z zs ih =>
    have h:=fit z (.head _)
    simp only [List.map_cons,encodeTuple_cons] at a b
    rw [List.length_cons,scan,run_seq,run_seq,run_seq,run_rdN (by decide : (6:Fin 42)≠1) (by decide) (by decide)
      z.1 _ _ _ (by simpa [run_prim,Prim.apply] using a) (by simpa [run_prim,Prim.apply] using tmp) (by omega),
      run_seq,run_rdN (by decide : (7:Fin 42)≠2) (by decide) (by decide) z.2 _ _ _
        (by simpa [run_prim,Prim.apply] using b) (by simpa [run_prim,Prim.apply] using tmp) (by omega),run_ifBit]
    simp only [select]
    by_cases yes : hd z.2
    · rw [if_pos yes,if_pos (by simpa [run_prim,Prim.apply] using yes)]
      apply ih <;> try (solve | simp [run_prim,Prim.apply,c,tmp])
      exact fun u hu =>fit u (.tail _ hu)
    · simp [yes,run_prim,Prim.apply]

noncomputable def finalM (B n L : ℕ) := parseM [1,2,3] (scan B n) (L+1) L
theorem selected (B L : ℕ) (f : W) (xs : List (W × W))
    (fit : ∀ z∈xs,z.1.length≤B ∧ z.2.length≤B)
    (lim : (encodeTuple [encodeTuple (xs.map Prod.fst),encodeTuple (xs.map Prod.snd),f]).length≤L) :
    (finalM B xs.length L).run (encodeTuple [encodeTuple (xs.map Prod.fst),encodeTuple (xs.map Prod.snd),f])=
      PMF.pure (select f xs) := by
  rw [finalM,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _
    rfl (by intro v hv;simp at hv;rcases hv with rfl|rfl|rfl <;> simp [GGM.length_encodeTuple'] at lim ⊢ <;> omega) lim]
  exact congrArg PMF.pure (scanned B f xs _ rfl rfl rfl rfl fit)

end Foundations.MerkleFreshEdge
