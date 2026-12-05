import Definitions.Def_Foundations_ParallelLazyGame

/-! One cached outer access per message, independently of the number of inner block calls. -/
namespace Foundations.ParallelCacheCapacity
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion NonceSealTape FeistelCachePorts FeistelCacheKernels
open ROMKDF
open FeistelCacheMachine (full)
open FeistelCacheTables (host)
open ParallelCachedSession (collect session)
def charge (q : Fin 3 × W) : ℕ := if q.1=0 then 1 else 0
abbrev Bounded {α : Type} (P : FeistelHybridRounds.Comp α) := OracleComp.IsCostBounded (Sum.elim (fun _ => 0) charge) P
theorem inner {n : ℕ} (xs : List W) (s : Block n) : Bounded (collect xs s) 0 := by
  induction xs generalizing s with
  | nil => exact .pure _ _
  | cons x xs ih =>
    exact (ProbOracleComp.isCostBounded_query charge (1,x)).bind (fun y => ih _)
theorem outer {p L n : ℕ} [NeZero p] (address : ParallelMACGame.Idx p L → W)
    (a : Tree (ParallelMACGame.Msg p L) (Block n)) (Q : ℕ) (h : a.IsQueryBounded Q) :
    Bounded (session address a) Q := by
  induction h with
  | pure => exact .pure _ _
  | liftBind m k q _ ih =>
    change Bounded (collect ((HashIndexedXor.positions m).toList.map address) (0:Block n) >>= _) (q+1)
    have next (z : Block n) : Bounded (ProbOracleComp.query (0,PRF.funWord z) >>= fun y =>
        session address (k (PRF.wordFun n y))) (q+1) := by
      have hh := (ProbOracleComp.isCostBounded_query charge (0,PRF.funWord z)).bind (fun y => ih (PRF.wordFun n y))
      simpa only [charge,ite_true,Nat.one_add] using hh
    simpa only [PFunctor.FreeM.bind_eq_bind,pure_bind,Nat.zero_add] using (inner ((HashIndexedXor.positions m).toList.map address) (0 : Block n)).bind next
private theorem cutoff {ι α σ : Type} {sp : ι → Type} (c : ι → ℕ) (size : σ → ℕ) (T : ℕ)
    (U V : (i : ι) → StateT σ PMF (sp i))
    (eq : ∀ i s,size s<T+1 → U i s=V i s)
    (grow : ∀ i s z,z∈(V i s).support → size z.2 ≤ size s+c i)
    {P : OracleComp sp α} {k : ℕ} (hk : OracleComp.IsCostBounded c P k)
    (s : σ) (fit : size s+k≤T) :
    (OracleComp.interpret U P).run s=(OracleComp.interpret V P).run s := by
  induction hk generalizing s with
  | pure a k => rfl
  | liftBind i f m _ ih =>
    simp only [OracleComp.run_interpret_bind,OracleComp.run_interpret_query,Probability.PMF.monad_bind_eq_bind]
    rw [eq i s (by omega)]
    apply Probability.PMF.bind_congr_on_support
    intro z hz;exact ih z.1 z.2 (by have := grow i s z hz; omega)


theorem cap {n : ℕ} (T : ℕ) (v : W → W) (P : FeistelHybridRounds.Comp W) (hP : Bounded P T) :
    ProbOracleComp.runWith (joint T n (ParallelOuterCache.parts n) 1 (host v)) P (ROM.empty,())=
      ProbOracleComp.runWith (full n (ParallelOuterCache.parts n) 1 (host v)) P (ROM.empty,()) := by
  let F := ParallelOuterCache.parts n
  let O := host v
  let coins := fun k => StateT.lift (m:=PMF) (σ:=ROM.State × Unit) (ProbComp.unifOracle k)
  let U := OracleComp.sumHandler coins (joint T n F 1 O)
  let V := OracleComp.sumHandler coins (full n F 1 O)
  apply cutoff (Sum.elim (fun _ => 0) charge) (fun s : ROM.State × Unit => s.1.publicLog.length)
    T U V _ _ hP _ (by simp [ROM.empty])
  · intro i s hs
    rcases i with k|⟨i,q⟩
    · rfl
    · by_cases e : i=1 <;> by_cases l : i<1 <;> simp [U,V,joint,full,localStep,transition,BoundedHost.hash,hs,e,l,PMF.map_comp,Function.comp_def]
  · intro i s z hz
    rcases i with k|⟨i,q⟩
    · change z∈((ProbComp.unifOracle k).map (·,s)).support at hz
      obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;simp
    · change z∈(full n F 1 O (i,q) s).support at hz
      simp only [full] at hz
      split at hz
      · obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;simp
      · split at hz
        · rename_i lt
          have iz : i=0 := Fin.ext (by change i.val<1 at lt;omega)
          obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
          change a.2.publicLog.length ≤ s.1.publicLog.length+charge (i,q)
          rw [ROM.hash_logged _ _ _ _ ha];simp [charge,iz]
        · obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;simp

theorem game {p L n : ℕ} [NeZero p] (address : ParallelMACGame.Idx p L → W) (v : W → W)
    (a : Tree (ParallelMACGame.Msg p L) (Block n)) (Q : ℕ) (h : a.IsQueryBounded Q) :
    (ProbOracleComp.runWith (joint Q n (ParallelOuterCache.parts n) 1 (host v)) (session address a) (ROM.empty,())).map Prod.fst=
      (Probability.PMF.uniformOfFintype (Block n → Block n)).map fun g =>
        [(transcript (g ∘ ParallelMACGame.hash (fun z => PRF.wordFun n (v (address z)))) a).1] := by
  rw [cap Q v _ (outer address a Q h)]
  exact ParallelLazyGame.session address v a
end Foundations.ParallelCacheCapacity
