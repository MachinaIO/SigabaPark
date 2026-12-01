import Definitions.Def_Foundations_IDFullReplay
/-! # Lower four native channels to one chronological commitment oracle
For fixed private bits and a precomputed transcript vector this is a pure
oracle program. Transcript replies, verifier decisions, and duplicate requests
are local. Only an unused verifier slot can submit a commitment. -/
namespace Foundations.IDSingleChallenge
open SigabaNeo Cslib IDNamedFork IDNormalHost IDNormalQueries IDFullReplay
abbrev Raw := fun _ : Fin 4 × W => W
abbrev Challenges (h : ℕ) := fun _ : W => C h
def choose {h : ℕ} (t : W) : (q : Option W) → OracleComp (Challenges h) (Spec h q)
  | none => pure t
  | some w => OracleComp.query w
noncomputable def lowerStep {r h : ℕ} (good : W → W → W → Prop) (q : Fin 4 × W) :
    StateT (S r h × List W) (OracleComp (Challenges h)) W :=
  OracleComp.withSampleList [] (fun t q s => OracleComp.interpret (choose t) (step good q s)) q
noncomputable def fresh (h : ℕ) (_ : W) := Probability.PMF.uniformOfFintype (C h)
private theorem evalStep {r h : ℕ} (good : W → W → W → Prop) (q : Fin 4 × W) (s : S r h × List W) :
    OracleComp.interpret (fresh h) (lowerStep good q s)=OracleComp.withSampleList [] (fixed good) q s := by
  obtain ⟨s,ts⟩ := s
  simp only [lowerStep,OracleComp.withSampleList,OracleComp.interpret_map,OracleComp.interpret_interpret,fixed]
  congr 1
  have e : (fun i => OracleComp.interpret (fresh h) (choose (h:=h) (ts.headD []) i))=source h (PMF.pure (ts.headD [])) := by
    funext i
    cases i with
    | none => change OracleComp.interpret (fresh h) (pure (ts.headD []) : OracleComp (Challenges h) W)=_
              rw [OracleComp.interpret_pure];rfl
    | some w => change OracleComp.interpret (fresh h) (OracleComp.query (spec:=Challenges h) w)=_
                rw [OracleComp.interpret_query];rfl
  rw [e]
def ask (o : Fin 4) (w : W) : OracleComp Raw W := OracleComp.query (o,w)
noncomputable def program {r h : ℕ} (A : Machine 4) (x bits : W) (views : List W)
    (good : W → W → W → Prop) :=
  (OracleComp.interpret (lowerStep (r:=r) (h:=h) good) (A.machine.runCoins ask bits x)).run (empty r h,views)
private theorem liftLaw {r h : ℕ} {X : Type} (good : W → W → W → Prop) (u : OracleComp Raw X) (s : S r h × List W) :
    OracleComp.interpret (fresh h) ((OracleComp.interpret (lowerStep good) u).run s)=
      (OracleComp.interpret (OracleComp.withSampleList [] (fixed good)) u).run s := by
  induction u using OracleComp.induction generalizing s with
  | pure x => simp [OracleComp.interpret_pure]
  | query_bind q k ih =>
    simp only [OracleComp.interpret_bind,OracleComp.interpret_query,StateT.run_bind,Probability.PMF.monad_bind_eq_bind]
    apply congrArg₂ PMF.bind (evalStep good q s)
    funext a
    exact ih a.1 a.2
theorem complete {r h : ℕ} (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (keep : W → W)
    (good : W → W → W → Prop) (laws : IDDirectBridge.Laws p I h vk keep good) (A : Machine 4) (x : W) :
    A.runWith (IDRepeatedHost.host p I vk sk) x (IDRepeatedHost.initial r)=
      (((Probability.PMF.iid (IDTranscript.transcript p I vk sk) A.time).map List.ofFn).bind fun ts =>
        (uniformWord A.time).bind fun bits =>
          (OracleComp.interpret (fresh h) (program (r:=r) A x bits ts good)).map fun a => (a.1,a.2.1)).map
        (fun a => (a.1,project keep a.2)) := by
  rw [IDFullReplay.full p I vk sk keep good laws A x]
  unfold prepared
  apply congrArg (PMF.map _)
  apply congrArg (PMF.bind _)
  funext ts
  apply Probability.PMF.bind_congr_on_support
  intro b hb
  have bl : b.length=A.time := by
    rw [uniformWord,Cslib.BitString.uniformList,PMF.mem_support_map_iff] at hb
    obtain ⟨v,_,rfl⟩ := hb;simp
  rw [IDReplayNative.run _ _ _ _ _ _ (by simp [capacity,IDPairLoader.outer,bl];omega),program,liftLaw]
  let raw : (q : Fin 4 × W) → ProbOracleComp Raw W := fun q => ProbOracleComp.query q
  let O := OracleComp.withSampleList [] (fixed (r:=r) (h:=h) good)
  have erase {X : Type} (u : OracleComp Raw X) (s : S r h × List W) :
      ProbOracleComp.runWith O (OracleComp.interpret raw u) s=(OracleComp.interpret O u).run s := by
    induction u using OracleComp.induction generalizing s with
    | pure x => simp [OracleComp.interpret_pure,ProbOracleComp.runWith_pure]
    | query_bind q k ih =>
      simp only [OracleComp.interpret_bind,OracleComp.interpret_query,raw,ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query,StateT.run_bind,Probability.PMF.monad_bind_eq_bind]
      exact congrArg _ (funext fun a => ih a.1 a.2)
  have eq := erase (A.machine.runCoins ask b x) (empty r h,ts)
  simp only [Turing.MultiTapePTM.interpret_runCoins,ask,OracleComp.interpret_query,raw] at eq
  exact congrArg (PMF.map (fun a => (a.1,a.2.1))) eq
end Foundations.IDSingleChallenge
