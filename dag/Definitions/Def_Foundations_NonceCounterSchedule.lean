import Definitions.Def_Foundations_PRFOutputBlocksReduction
import Definitions.Def_Foundations_DeterministicCounter

/-! Boneh–Shoup 5.5.2. With capacity L the j-th counter for nonce v is
v * L + j. A public schedule may select arbitrary distinct nonces in any
order and need not exhaust the available nonce space. -/
namespace Foundations.NonceCounterSchedule
open Cslib SigabaNeo PRFOutputBlocks

def schedule (n Q V L : ℕ) (hn : V*L ≤ 2^n) (v : Fin Q ↪ Fin V) :
    Fin (Q*L) ↪ BitString n :=
  finProdFinEquiv.symm.toEmbedding |>.trans
    ((v.prodMap (Function.Embedding.refl (Fin L))).trans
      (finProdFinEquiv.toEmbedding.trans (DeterministicCounter.counters n (V*L) hn)))

theorem address (n Q V L : ℕ) (hn : V*L ≤ 2^n) (v : Fin Q ↪ Fin V) (i : Fin Q) (j : Fin L) :
    ((BitString.equivFin n) (schedule n Q V L hn v (finProdFinEquiv (i,j)))).val =
      (v i).val*L+j.val := by
  simp [schedule,DeterministicCounter.counters,finProdFinEquiv_apply_val,Nat.add_comm,Nat.mul_comm]

end Foundations.NonceCounterSchedule
