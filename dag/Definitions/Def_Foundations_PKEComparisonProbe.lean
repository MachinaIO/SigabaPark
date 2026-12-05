import Definitions.Def_Foundations_NMAC_CompareCost
import Definitions.Def_Foundations_PKE_HybridBootstrap
import Definitions.Def_Foundations_PKEPublicComparison

/-! A one-query comparison on tapes. The private reference is copied from the
closed machine's output. The oracle answer is truncated at the declared
capacity before comparison; the PKE instantiation bounds every ciphertext. -/
namespace Foundations.PKE.ComparisonProbe
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeMachine MultiTapeTM MRoutine TidyRun
open ElGamalM
open NMAC.ComparePhase (progHost runs_progHost compareEmit runs_compareEmit request mEmb pEmb)
abbrev W := List Bool
def ports : Fin 3 ↪ Fin 8 := ⟨Fin.natAdd 5,Fin.natAdd_injective _ _⟩
def prep (q : W) (l : ℕ) : Prog 8 := NumberKit.emitW (ports tIn) (request q l)
def ready (w q : W) (l : ℕ) := Function.update (inputStore (0:Fin 8) w) (ports tIn) (request q l)
def replied (w q : W) (l : ℕ) (v : W) := Function.update (ready w q l) (ports tOut) v
def cap (q : W) (l B : ℕ) := B+(request q l).length+l+1
noncomputable def tailPTM (q : W) (l : ℕ) :=
  (progHost (prep q l)).seq ((queryPhase (0:Fin 1) ports).seq (compareEmit 0 (ports tOut) 7))
def tailTime (q : W) (l B : ℕ) :=
  timeBound (prep q l) B + (queryTime q.length l + (2*(cap q l B+1)+3+4))

theorem runs_tail (w q : W) (l B : ℕ) (hw : w.length≤B) (x out : W) :
    (tailPTM q l).RunsWords x (inputStore 0 w) out (tailTime q l B)
      (List.take l <$> ProbOracleComp.query (0,q)) (fun v => NMAC.ComparePhase.result (replied w q l v) 0 (ports tOut) 7)
      (fun v => [decide (w=v)]) := by
  have hp := runs_progHost (prep q l) (wf_of_lf _ (DHM.lf_emitW ..)) (NumberKit.coinFree_emitW ..)
    (inputStore 0 w) x out B ((maxLen_inputStore ..).trans hw)
  have hp' : run (prep q l) (inputStore 0 w) = ready w q l := by
    simp [prep,NumberKit.run_emitW,ready,inputStore,ports,tIn]
  rw [hp'] at hp
  have hq := runsWords_queryPhase (0:Fin 1) ports q l (ready w q l) (by simp [ready,request]) (by simp [ready,inputStore,ports,tIn,tOut]) (by simp [ready,inputStore,ports,tIn]) x (out++[])
  apply hp.seq_pure_left
  apply MultiTapePTM.RunsWords.seq_pure_right (emit₂ := fun v => [decide (w=v)]) _ hq
  · intro v τ O s s' hv
    rw [ProbOracleComp.runWith_map,ProbOracleComp.runWith_query] at hv
    obtain ⟨u,_,he⟩ := (PMF.mem_support_map_iff ..).mp hv
    have hv' : u.1.take l = v := congrArg Prod.fst he
    have hl : v.length ≤ l := by rw [← hv'];exact List.length_take_le .. 
    have hm : maxLen (replied w q l v) ≤ cap q l B := by
      apply (maxLen_le_iff ..).2; intro i
      fin_cases i <;> simp [replied,ready,ports,tIn,tOut,inputStore,cap,Function.update_apply] <;> omega
    have h₀ : replied w q l v 0=w := by simp [replied,ready,inputStore,ports,tOut,tIn]
    have h₁ : replied w q l v (ports tOut)=v := Function.update_self ..
    have hh := runs_compareEmit 0 (ports tOut) 7 _ (replied w q l v) hm x (out++[]++[])
    rw [h₀,h₁] at hh
    exact hh
  · intro a b h
    simpa only [Function.update_self] using congrArg (fun z : Store 8 × W => z.1 (ports tOut)) h

end Foundations.PKE.ComparisonProbe
