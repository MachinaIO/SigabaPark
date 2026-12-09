import Definitions.Def_Foundations_CramerShoup_RedExchangeRoutine

/-! # External query with a sampled request and correlated private continuation -/
namespace Foundations.RandomNonceExchange
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine EtMR ElGamalM
open CSM
open CSM.QueryPhase CSM.ExchangeRoutine
open CSM.LocalRoutine (input)
variable (C : CramerShoup.Comp)

theorem step {ops : ℕ} {S : Type} (O : Fin ops × List Bool → StateT S PMF (List Bool))
    (op : Fin ops) (Mc M N : Machine) (hm : M.tapes ≤ Mc.tapes) (hn : N.tapes ≤ Mc.tapes)
    (L lim B : ℕ) (q st : List Bool) (μ : PMF (List Bool × List Bool)) (hL : L+1 ≤ nn C) (hs : st.length ≤ nn C)
    (hspace : 4*nn C+4 ≤ B) (hM : M.time ≤ B) (hN : N.time ≤ B)
    (hI : (input false st (q.take (L+1))).length ≤ B)
    (prep : M.run (input false st (q.take (L+1))) = μ.map (fun x => encodeTuple [x.1,x.2]))
    (hc : ∀ x∈μ.support, x.1.length < nn C ∧ x.2.length < nn C)
    (out : List Bool × List Bool → List Bool → PMF (List Bool × List Bool))
    (post : ∀ x∈μ.support, ∀ a, N.run (MultiTapeTM.frame (a.take (CommitQuery.limit C lim)) ++ x.2) =
      (out x a).map fun r => encodeTuple [r.1,r.2])
    (fit : ∀ x∈μ.support, ∀ a r, r ∈ (out x a).support → r.1.length < nn C ∧ r.2.length < nn C) :
    Relay.FwdRuns O (ExchangeRoutine.routine C op Mc M N hm hn L lim B false) (Inline.layout q [] st)
      (fun u => μ.bind fun x => (O (op,x.1) u).bind fun (a,u') => (out x a).map fun r => (Inline.layout q r.1 r.2,u')) := by
  let I := input false st (q.take (L+1))
  let P := ProbOracleComp.sample (draw M I) >>= fun y => continueLaw C op Mc N false q y lim
  have good : ∀ y ∈ (M.run I).support, Good C y := by
    rw [prep]; intro y hy
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact ⟨_,_,rfl,(hc x hx).1,(hc x hx).2⟩
  have sr : SRuns (engine C op Mc M N hm hn L lim false) (clock C M N L lim B false)
      (fun z => z = G Mc q (lv [] st)) (fun _ => P) := by
    rintro _ rfl; exact at_engine C op Mc M N hm hn L lim B false q st hL hs hspace hI hM hN good
  have fin (x : List Bool × List Bool) (hx : x∈μ.support) (a : List Bool) (u : S) :
      let J := MultiTapeTM.frame (a.take (CommitQuery.limit C lim)) ++ x.2
      ProbOracleComp.runWith O (finishLaw C Mc N false q J) u =
        (out x a).map fun r => (G Mc q (lv r.1 r.2),u) := by
    intro J
    simp only [finishLaw,ProbOracleComp.runWith_map,ProbOracleComp.runWith_sample,PMF.map_comp]
    change (N.run J).map _ = _
    rw [post x hx,PMF.map_comp,← PMF.bind_pure_comp,← PMF.bind_pure_comp]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro r hr
    simp only [Function.comp_apply,finalView,Prod.map,id,LocalRoutine.run_store_step C J _ _ (fit x hx a r hr).1 (fit x hx a r hr).2]
  have law (u : S) : ProbOracleComp.runWith O P u =
      μ.bind fun x => (O (op,x.1) u).bind fun (a,v) => (out x a).map fun r => (G Mc q (lv r.1 r.2),v) := by
    simp only [P,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,PMF.bind_map,Function.comp_apply]
    change (M.run I).bind _ = _
    rw [prep,PMF.bind_map]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro x hx
    simp only [continueLaw,req,cont,encodeTuple_cons,encodeTuple_nil,List.append_nil,peel_frame,peel_single,
      ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,Function.comp_apply,fin x hx,PMF.bind_pure_comp]
  simpa only [ExchangeRoutine.routine,layout_G,law] using fwdRuns_of_sruns O _ _ sr _ rfl

end Foundations.RandomNonceExchange
