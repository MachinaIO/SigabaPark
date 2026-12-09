import Definitions.Def_Foundations_IDSessionRun
/-! # Real-game law for the resumed four-channel client -/
namespace Foundations.IDResumedGame
open SigabaNeo Cslib IDNamedFork IDNormalHost IDSingleChallenge IDSessionResume
theorem erase {h : ℕ} {X : Type} (u : OracleComp (Challenges h) X) (l : List (W × C h)) :
    Prod.fst <$> ((OracleComp.interpret (m:=StateT _ (OracleComp _)) record u).run l)=u := by
  induction u using OracleComp.induction generalizing l with
  | pure x => simp [OracleComp.interpret_pure]
  | query_bind q k ih =>
    simp only [OracleComp.interpret_bind,OracleComp.interpret_query,StateT.run_bind]
    change Prod.fst <$> ((record q l) >>= fun p => ((OracleComp.interpret (m:=StateT _ (OracleComp _)) record (k p.1)).run p.2))=_
    rw [record,bind_map_left,map_bind]
    apply congrArg (fun f => (OracleComp.query (spec:=Challenges h) q >>= f))
    funext c
    exact ih c (l++[(q,c)])
theorem forget (r h : ℕ) (A : Machine 4) (x bits : W) (ts : List W) (g : W → W → W → Prop) :
    (fun a => (a.1,a.2.1)) <$> IDSessionRun.client (r:=r) (h:=h) A x bits ts g=
      program (r:=r) (h:=h) A x bits ts g := by
  rw [IDSessionRun.run,Functor.map_map]
  exact erase _ []
theorem real {r h : ℕ} (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (keep : W → W)
    (g : W → W → W → Prop) (laws : IDDirectBridge.Laws p I h vk keep g) (A : Machine 4) (x : W) :
    A.runWith (IDRepeatedHost.host p I vk sk) x (IDRepeatedHost.initial r)=
      (((Probability.PMF.iid (IDTranscript.transcript p I vk sk) A.time).map List.ofFn).bind fun ts =>
        (uniformWord A.time).bind fun bits =>
          (OracleComp.interpret (fresh h) (IDSessionRun.client (r:=r) A x bits ts g)).map
            fun a => (a.1, project keep a.2.1.1)) := by
  rw [IDSingleChallenge.complete p I vk sk keep g laws A x,PMF.map_bind]
  congr 1
  funext ts
  rw [PMF.map_bind]
  congr 1
  funext b
  rw [←forget r h A x b ts g,OracleComp.interpret_map]
  simp only [PMF.monad_map_eq_map,PMF.map_comp,Function.comp_def]
end Foundations.IDResumedGame
