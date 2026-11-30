import Definitions.Def_Foundations_CramerShoup_RedExchangeRoutine

/-! # External query with a deterministic request and private continuation -/
namespace Foundations.NonceRouteExchange
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR ElGamalM
open CSM
open CSM.QueryPhase CSM.ExchangeRoutine
open CSM.LocalRoutine (input)
variable (C : CramerShoup.Comp)

theorem step {ops : ℕ} {S : Type} (O : Fin ops × List Bool → StateT S PMF (List Bool))
    (op : Fin ops) (Mc M N : Machine) (hm : M.tapes ≤ Mc.tapes) (hn : N.tapes ≤ Mc.tapes)
    (L lim B : ℕ) (q st reqWord saved : List Bool) (hL : L+1 ≤ nn C) (hs : st.length ≤ nn C)
    (hspace : 4*nn C+4 ≤ B) (hM : M.time ≤ B) (hN : N.time ≤ B)
    (hI : (input false st (q.take (L+1))).length ≤ B)
    (prep : M.run (input false st (q.take (L+1))) = PMF.pure (encodeTuple [reqWord,saved]))
    (hr : reqWord.length < nn C) (hc : saved.length < nn C)
    (out : List Bool → PMF (List Bool × List Bool))
    (post : ∀ a, N.run (MultiTapeTM.frame (a.take (CommitQuery.limit C lim)) ++ saved) =
      (out a).map fun r => encodeTuple [r.1,r.2])
    (fit : ∀ a r, r ∈ (out a).support → r.1.length < nn C ∧ r.2.length < nn C) :
    Relay.FwdRuns O (ExchangeRoutine.routine C op Mc M N hm hn L lim B false) (Inline.layout q [] st)
      (fun u => (O (op,reqWord) u).bind fun (a,u') => (out a).map fun r => (Inline.layout q r.1 r.2,u')) := by
  let I := input false st (q.take (L+1))
  let p := encodeTuple [reqWord,saved]
  let P := ProbOracleComp.sample (draw M I) >>= fun y => continueLaw C op Mc N false q y lim
  have good : ∀ y ∈ (M.run I).support, Good C y := by
    rw [prep]; intro y hy; rw [PMF.mem_support_pure_iff] at hy; subst y
    exact ⟨_,_,rfl,hr,hc⟩
  have sr : SRuns (engine C op Mc M N hm hn L lim false) (clock C M N L lim B false)
      (fun z => z = G Mc q (lv [] st)) (fun _ => P) := by
    rintro _ rfl; exact at_engine C op Mc M N hm hn L lim B false q st hL hs hspace hI hM hN good
  have fin (a : List Bool) (u : S) :
      let J := MultiTapeTM.frame (a.take (CommitQuery.limit C lim)) ++ saved
      ProbOracleComp.runWith O (finishLaw C Mc N false q J) u =
        (out a).map fun r => (G Mc q (lv r.1 r.2),u) := by
    intro J
    simp only [finishLaw,ProbOracleComp.runWith_map,ProbOracleComp.runWith_sample,PMF.map_comp]
    change (N.run J).map _ = _
    rw [post,PMF.map_comp,← PMF.bind_pure_comp,← PMF.bind_pure_comp]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro r hr
    simp only [Function.comp_apply,finalView,Prod.map,id,LocalRoutine.run_store_step C J _ _ (fit a r hr).1 (fit a r hr).2]
  have law (u : S) : ProbOracleComp.runWith O P u =
      (O (op,reqWord) u).bind fun (a,v) => (out a).map fun r => (G Mc q (lv r.1 r.2),v) := by
    simp only [P,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,PMF.bind_map,Function.comp_apply]
    change (M.run I).bind _ = _
    rw [prep,PMF.pure_bind]
    simp only [continueLaw,req,cont,encodeTuple_cons,encodeTuple_nil,List.append_nil,peel_frame,peel_single,
      ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,Function.comp_apply,fin,PMF.bind_pure_comp]
  simpa only [ExchangeRoutine.routine,layout_G,law] using fwdRuns_of_sruns O _ _ sr _ rfl

end Foundations.NonceRouteExchange
