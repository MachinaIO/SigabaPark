import Definitions.Def_Foundations_Cascade_ForwardPhases

/-! # Observable law of a cascade preparation and resumption

Against a deterministic host the returned word is fed to the resumption
machine together with the private continuation. Only continuations emitted
by preparation need a resumption law.
-/
namespace Foundations.Cascade.ForwardPhases
open SigabaNeo SigabaNeo.Tape Cslib Turing
open MRoutine EtMR GGMRoutine Yao.HandlerLocal NMAC.Forward

theorem realizes (M : Machine) (T E H R : ℕ) (q es : Word) (hq : q.length≤T) (he : es.length≤E)
    (prep : PMF (Word × Word)) (V : Word → Word)
    (O : Fin 1 × Word → StateT Unit PMF Word)
    (post : Word × Word → PMF (Word × Word))
    (hpre : M.run (encodeTuple [q,es]) = prep.map (fun z => encodeTuple [NMAC.ComparePhase.request z.1 R,z.2]))
    (hb : ∀ z∈prep.support,z.1.length≤H ∧ z.2.length≤E)
    (host : ∀ z∈prep.support,O (0,z.1) ()=PMF.pure (V z.1,()))
    (hpost : ∀ z∈prep.support,M.run (encodeTuple [q,encodeTuple [(V z.1).take R,z.2]]) =
      (post z).map (fun r => encodeTuple [r.1,r.2])) :
    Relay.FwdRuns O (routine M T E H R) (Inline.layout q [] es)
      (fun u => (prep.bind post).map fun r => (Inline.layout q r.1 r.2,u)) := by
  have hh := fwdRuns_of_sruns O _ _ (runs M T E H R q es hq he prep hpre hb) _ rfl
  apply Eq.mp _ hh
  congr 1
  funext u
  cases u
  let pp := prep.map (fun z => (NMAC.ComparePhase.request z.1 R,z.2))
  have hp : M.run (encodeTuple [q,es]) = pp.map (fun v => encodeTuple [v.1,v.2]) := by
    simpa [pp,PMF.map_comp,Function.comp_def] using hpre
  have hd := program_pair M T E q es hq pp hp
  rw [show pp = _ from rfl,PMF.map_comp] at hd
  simp only [call,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,hd,PMF.bind_map,
    PMF.bind_bind,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  simp only [Function.comp_apply,tailLaw,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,
    G_eW,G_zero,lv,ite_true,read_request,host z hz,PMF.pure_map,PMF.pure_bind,
    ProbOracleComp.runWith_pure,Prod.map_apply,id_eq]
  simp only [second,packStore,G_zero,G_eW,lv,ite_true,show (2 : Fin 42) ≠ 1 by decide,ite_false,
    ProbOracleComp.runWith_sample]
  change (ProbComp.eval (program M T (packed R E) q (encodeTuple [(V z.1).take R,z.2]))).map _ = _
  rw [program_pair _ _ _ _ _ hq (post z) (hpost z hz),PMF.map_comp]
  simp only [Function.comp_def,layout_G]

end Foundations.Cascade.ForwardPhases
