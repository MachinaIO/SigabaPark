import Definitions.Def_Foundations_IDNormalQueries
import Definitions.Def_Foundations_IDReplayNative
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
/-! # Presampled honest transcripts in the full four-channel experiment
Draw a vector of independent honest transcripts before running the attacker.
Every external call advances its position, and only a pre-impersonation
transcript request sees that entry. The saved private bits and transcript
vector can both be held fixed during replay. -/
namespace Foundations.IDFullReplay
open SigabaNeo Cslib Turing IDNamedFork IDNormalHost IDNormalQueries
noncomputable def fixed {r h : ℕ} (good : W → W → W → Prop) (t : W)
    (q : Fin 4 × W) (s : S r h) :=
  OracleComp.interpret (source h (PMF.pure t)) (step good q s)
private theorem averaged {r h : ℕ} (T : PMF W) (good : W → W → W → Prop) (q : Fin 4 × W) (s : S r h) :
    T.bind (fun t => fixed good t q s)=handler T good q s := by
  simp only [fixed,interprets]
  unfold handler
  split
  · split
    · exact PMF.bind_const .. 
    · simp only [PMF.pure_map];exact PMF.bind_pure_comp (fun t => (t,s)) T
  · exact PMF.bind_const ..
private theorem coins {σ : Type} (A : Machine 4) (o : Fin 4 × W → StateT σ PMF W) (x : W) (s : σ) :
    A.runWith o x s=(uniformWord A.time).bind fun b =>
      ProbOracleComp.runWith o (A.machine.runCoins (fun op w => ProbOracleComp.query (op,w)) b x) s := by
  let raw (op : Fin 4) (w : W) : ProbOracleComp (fun _ : Fin 4 × W => W) W := ProbOracleComp.query (op,w)
  let handle := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) o
  let coin : ProbOracleComp (fun _ : Fin 4 × W => W) Bool := ProbOracleComp.sample (ProbComp.uniform Bool)
  have hc (u : σ) : (OracleComp.interpret handle coin).run u=(Probability.PMF.uniformOfFintype Bool).map (fun bit => (bit,u)) := by
    change ProbOracleComp.runWith o (ProbOracleComp.sample (ProbComp.uniform Bool)) u=_
    rw [ProbOracleComp.runWith_sample,ProbComp.eval_uniform]
  have eq := A.machine.run_interpret_runConfigFrom_eq_coins coin raw handle hc A.time (A.machine.initialConfig x) s
  change ProbOracleComp.runWith o (_ <$> A.machine.runConfigFrom coin raw A.time (A.machine.initialConfig x)) s=_
  rw [ProbOracleComp.runWith_map]
  change (PMF.map _ ((OracleComp.interpret handle _).run s))=_
  rw [eq,PMF.map_bind]
  apply congrArg (PMF.bind (uniformWord A.time))
  funext bits
  exact (ProbOracleComp.runWith_map o _ _ s).symm
def capacity (A : Machine 4) (x : W) := 2*(A.time+x.length)+2
noncomputable def prepared {r h : ℕ} (A : Machine 4) (x : W) (T : PMF W) (good : W → W → W → Prop) :
    PMF (W × S r h) :=
  ((Probability.PMF.iid T A.time).map List.ofFn).bind fun ts =>
    (uniformWord A.time).bind fun bits =>
      ((IDReplayNative.machine A (capacity A x)).runWith
        (OracleComp.withSampleList [] (fixed good)) (IDPairLoader.outer bits x) (empty r h,ts)).map
        fun a => (a.1,a.2.1)
theorem normalized {r h : ℕ} (A : Machine 4) (x : W) (T : PMF W) (good : W → W → W → Prop) :
    A.runWith (handler T good) x (empty r h)=prepared A x T good := by
  have H := (A.machine.query_bounds_runOracle A.time x).1.run_interpret_presample T [] (fixed good) (empty r h)
  simp only [averaged] at H
  change _=A.runWith (handler T good) x (empty r h) at H
  rw [← H]
  unfold prepared
  apply congrArg (PMF.bind _)
  funext ts
  change (A.runWith _ x (empty r h,ts)).map _=_
  rw [coins,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro b hb
  have bl : b.length=A.time := by
    rw [uniformWord,Cslib.BitString.uniformList,PMF.mem_support_map_iff] at hb
    obtain ⟨v,_,rfl⟩ := hb
    simp
  rw [IDReplayNative.run _ _ _ _ _ _ (by simp [capacity,IDPairLoader.outer,bl];omega)]
theorem full {r h : ℕ} (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (keep : W → W)
    (good : W → W → W → Prop) (laws : IDDirectBridge.Laws p I h vk keep good) (A : Machine 4) (x : W) :
    A.runWith (IDRepeatedHost.host p I vk sk) x (IDRepeatedHost.initial r)=
      (prepared (h:=h) A x (IDTranscript.transcript p I vk sk) good).map (fun a => (a.1,project keep a.2)) := by
  rw [normalization p I vk sk keep good laws A x,normalized]
end Foundations.IDFullReplay
