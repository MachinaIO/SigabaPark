import Definitions.Def_Foundations_FeistelCacheTables
import Definitions.Def_Foundations_ParallelReplyFold

/-! # A lazy ideal outer evaluator for PMAC₀ (Boneh–Shoup 6.11)
Port zero evaluates a persistent random n-bit function. Port one calls the
external inner primitive, and port two normalizes a reply to an n-bit word.
One compiled machine handles all three ports throughout the caller's run. -/
namespace Foundations.ParallelOuterCache
open SigabaNeo Cslib NonceSealTape FeistelCacheTables
def normal (n : ℕ) (q : W) := PRF.funWord (ParallelReplyFold.bits n q)
noncomputable def parts (n : ℕ) : Fin 3 → Machine := fun _ => ParallelReplyFold.block n
noncomputable def machine (n : ℕ) (A : Machine 3) := FeistelCacheMachine.machine n (parts n) 1 A
def ports (n : ℕ) (g : BitString n → BitString n) (v : W → W) (i : Fin 3) (q : W) :=
  if i=0 then PRF.funWord (g (PRF.wordFun n q)) else if i=1 then v q else normal n q
theorem run (n : ℕ) (v : W → W) (hv : ∀ q,(v q).length≤n) (A : Machine 3) (x : W) :
    ((machine n A).runWith (host v) x ()).map Prod.fst =
      (Probability.PMF.uniformOfFintype (BitString n → BitString n)).bind fun g =>
        (A.runWith (FeistelHybridRounds.oracle (ports n g v)) x ()).map Prod.fst := by
  have eq := eager n (parts n) (fun _ => normal n) (fun _ q => ParallelReplyFold.word n q) 1 v hv A x
  have marginal : (Probability.PMF.uniformOfFintype (FeistelHybridSecurity.Tables n)).map
      (fun t => t 0) = Probability.PMF.uniformOfFintype (BitString n → BitString n) := by
    rw [←Probability.PMF.pi_uniformOfFintype];exact Probability.PMF.pi_map_eval _ 0
  rw [←marginal,PMF.bind_map]
  apply eq.trans
  congr 1
  funext t
  have same : mixed n (fun _ => normal n) 1 v t = ports n (t 0) v := by
    funext i q
    fin_cases i <;> rfl
  rw [same];rfl
end Foundations.ParallelOuterCache
