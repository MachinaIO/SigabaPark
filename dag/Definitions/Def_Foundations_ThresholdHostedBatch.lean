import Definitions.Def_Foundations_CramerShoup_RedJointCost
import Definitions.Def_Foundations_ThresholdBatchTransaction

/-! # Running randomized auxiliary batches against one real stateful host call -/
namespace Foundations.ThresholdHostedBatch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR ElGamalM CSM
open QueryPhase ExchangeRoutine
open LocalRoutine (input)
abbrev Word := List Bool

theorem transaction {ops : ℕ} {τ α : Type} (C : CramerShoup.Comp) (O : Fin ops × Word → StateT τ PMF Word)
    (op : Fin ops) (Mc M N : Machine) (hm : M.tapes≤Mc.tapes) (hn : N.tapes≤Mc.tapes)
    (L lim B : ℕ) (q st : Word) (hL : L+1≤nn C) (hs : st.length≤nn C)
    (hspace : 4*nn C+4≤B) (hM : M.time≤B) (hN : N.time≤B)
    (hI : (input false st (q.take (L+1))).length≤B)
    (aux : PMF α) (request save : α → Word) (out : α → Word → PMF (Word × Word))
    (prep : M.run (input false st (q.take (L+1)))=aux.map (fun z => encodeTuple [request z,save z]))
    (width : ∀ z ∈ aux.support,(request z).length<nn C ∧ (save z).length<nn C)
    (resume : ∀ z ∈ aux.support, ∀ a,
      N.run (MultiTapeTM.frame (a.take (CommitQuery.limit C lim))++save z) =
        (out z a).map (fun r => encodeTuple [r.1,r.2]))
    (fit : ∀ z ∈ aux.support, ∀ a r,r ∈ (out z a).support → r.1.length<nn C ∧ r.2.length<nn C) :
    Relay.FwdRuns O (ExchangeRoutine.routine C op Mc M N hm hn L lim B false) (Inline.layout q [] st)
      (fun u => aux.bind (fun z => (O (op,request z) u).bind (fun y =>
        (out z y.1).map (fun r => (Inline.layout q r.1 r.2,y.2))))) := by
  let I := input false st (q.take (L+1))
  let P := ProbOracleComp.sample (draw M I) >>= fun p => continueLaw C op Mc N false q p lim
  have good : ∀ p ∈ (M.run I).support,Good C p := by
    rw [prep];intro p hp
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hp
    exact ⟨_,_,rfl,width z hz⟩
  have sr : SRuns (engine C op Mc M N hm hn L lim false) (clock C M N L lim B false)
      (fun v => v=G Mc q (lv [] st)) (fun _ => P) := by
    rintro _ rfl
    exact at_engine C op Mc M N hm hn L lim B false q st hL hs hspace hI hM hN good
  have fin (z : α) (hz : z ∈ aux.support) (a : Word) (u : τ) :
      let J := MultiTapeTM.frame (a.take (CommitQuery.limit C lim))++save z
      ProbOracleComp.runWith O (finishLaw C Mc N false q J) u =
        (out z a).map (fun r => (G Mc q (lv r.1 r.2),u)) := by
    intro J
    simp only [finishLaw,ProbOracleComp.runWith_map,ProbOracleComp.runWith_sample,PMF.map_comp]
    change (N.run J).map _ = _
    rw [resume z hz a,PMF.map_comp,← PMF.bind_pure_comp,← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro r hr
    simp only [Function.comp_apply,finalView,Prod.map,id,LocalRoutine.run_store_step C J _ _ (fit z hz a r hr).1 (fit z hz a r hr).2]
  have law (u : τ) : ProbOracleComp.runWith O P u =
      aux.bind (fun z => (O (op,request z) u).bind (fun y =>
        (out z y.1).map (fun r => (G Mc q (lv r.1 r.2),y.2)))) := by
    simp only [P,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,PMF.bind_map,Function.comp_apply]
    change (M.run I).bind _ = _
    rw [prep,PMF.bind_map]
    apply Probability.PMF.bind_congr_on_support
    intro z hz
    simp only [Function.comp_apply,continueLaw,req,cont,encodeTuple_cons,encodeTuple_nil,List.append_nil,
      peel_frame,peel_single,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,fin z hz,PMF.bind_pure_comp]
  simpa only [ExchangeRoutine.routine,layout_G,law] using fwdRuns_of_sruns O _ _ sr _ rfl

end Foundations.ThresholdHostedBatch
