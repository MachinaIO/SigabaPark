import Definitions.Def_Foundations_IDBankInstall
/-! # One closed tape program for both repeated-session replay passes
Saved private coins, the attacker input, and the variable challenge vector are
ordinary input data. The resulting chronological log retains the first r
commitments, including the commitment of every admissible nomination. -/
namespace Foundations.IDCompiledPass
open SigabaNeo Cslib Turing IDNamedFork IDNativeReplay IDBankRouting SigabaNeo.Inline
private theorem logLaw {h : ℕ} {X : Type} (u : OracleComp Spec X) (s : S h) :
    let report := OracleComp.runWithAnswers (fun _ => false)
      (OracleComp.interpret (fun q => ask h q.1 q.2) u) s.2.1
    ProbOracleComp.runWith (fun q st => PMF.pure (next q.2 st)) (OracleComp.interpret (fun q => raw q.1 q.2) u) s=
      PMF.pure (report.1,s.1,s.2.1.drop report.2.length,s.2.2++report.2.take s.2.1.length) := by
  induction u using OracleComp.induction generalizing s with
  | pure x => simp [OracleComp.interpret_pure,ProbOracleComp.runWith_pure]
  | query_bind q cont ih =>
    simp only [OracleComp.interpret_bind,OracleComp.interpret_query,raw,ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query,PMF.pure_bind,ask,map_bind,OracleComp.runWithAnswers_query_bind]
    simp only [raw,ask] at ih
    rw [ih]
    simp only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_apply,OracleComp.runWithAnswers_query_bind]
    obtain ⟨x,xs,l⟩ := s
    cases xs <;> simp [next,List.drop_tail,List.append_assoc]


noncomputable def machine (A : Machine 1) (N r h : ℕ) :=
  IDBankInstall.machine (IDReplayNative.machine A N) N r h
theorem execution {r h : ℕ} (A : Machine 1) (N : ℕ) (x b : W) (v : Fin r → C h)
    (len : (IDPairLoader.outer b x).length≤N) :
    let src := IDPairLoader.outer b x
    let val := evaluate A x b v
    (machine A N r h).run (enc (src,List.ofFn v,[]))=
      PMF.pure (pairOut val.1 (enc (src,(List.ofFn v).drop val.2.length,val.2.take r))) := by
  dsimp only
  have inv : Inv N (IDBankInstall.V (IDReplayNative.machine A N) N) r (IDPairLoader.outer b x,List.ofFn v,[]) :=
    ⟨len,by simp,by simp⟩
  rw [machine,IDBankInstall.run _ _ _ _ _ inv,IDReplayNative.run _ _ _ _ _ _ len]
  have L := logLaw (A.machine.runCoins baseAsk b x) (IDPairLoader.outer b x,List.ofFn v,[])
  simp only [MultiTapePTM.interpret_runCoins,baseAsk,OracleComp.interpret_query] at L
  change (ProbOracleComp.runWith _ (A.machine.runCoins raw b x) (IDPairLoader.outer b x,List.ofFn v,[])).map (fun z => pairOut z.1 (enc z.2))=_
  rw [L,PMF.pure_map]
  simp [evaluate,program]
end Foundations.IDCompiledPass
