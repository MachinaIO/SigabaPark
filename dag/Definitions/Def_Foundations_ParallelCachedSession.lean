import Definitions.Def_Foundations_ParallelOuterCache
import Definitions.Def_Foundations_ParallelMACGame

/-! A whole-message PMAC program for the two active ports of the lazy outer evaluator.
The inner addresses are supplied as words and the outer call uses their XOR. -/
namespace Foundations.ParallelCachedSession
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion HashIndexedXor
open FeistelHybridRounds (Comp)
open ParallelMACGame (Msg Idx hash)
abbrev W := List Bool
def collect {n : ℕ} : List W → Block n → Comp (Block n)
  | [],s => pure s
  | x::xs,s => do
    let y ← ProbOracleComp.query (1,x)
    collect xs (s+PRF.wordFun n y)
noncomputable def session {p L n : ℕ} [NeZero p] (address : Idx p L → W) :
    Tree (Msg p L) (Block n) → Comp W
  | .pure b => pure [b]
  | .liftBind q k => do
    let h ← collect ((positions q).toList.map address) (0 : Block n)
    let y ← ProbOracleComp.query (0,PRF.funWord h)
    session address (k (PRF.wordFun n y))
theorem fold {n : ℕ} (g : Block n → Block n) (v : W → W) (xs : List W) (s : Block n) :
    ProbOracleComp.runWith (FeistelHybridRounds.oracle (ParallelOuterCache.ports n g v)) (collect xs s) ()=
      PMF.pure (s+(xs.map (fun x => PRF.wordFun n (v x))).sum,()) := by
  induction xs generalizing s with
  | nil => simp [collect,ProbOracleComp.runWith_pure]
  | cons x xs ih =>
    simp [collect,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
      FeistelHybridRounds.oracle,ParallelOuterCache.ports,ih,add_assoc]
theorem play {p L n : ℕ} [NeZero p] (address : Idx p L → W) (g : Block n → Block n) (v : W → W)
    (a : Tree (Msg p L) (Block n)) :
    ProbOracleComp.runWith (FeistelHybridRounds.oracle (ParallelOuterCache.ports n g v)) (session address a) ()=
      PMF.pure ([(transcript (g ∘ hash (fun z => PRF.wordFun n (v (address z)))) a).1],()) := by
  induction a with
  | pure b => rfl
  | liftBind q k ih =>
    simp only [session,ProbOracleComp.runWith_bind,fold,PMF.pure_bind,zero_add,ProbOracleComp.runWith_query,
      FeistelHybridRounds.oracle,ParallelOuterCache.ports,ite_true,PRF.wordFun_funWord,ih]
    have eq : ((((positions q).toList.map address).map (fun x => PRF.wordFun n (v x))).sum) =
      hash (fun z => PRF.wordFun n (v (address z))) q := by simp [ParallelMACGame.hash,sumHom]
    rw [eq]
    rfl
end Foundations.ParallelCachedSession
