import Definitions.Def_Foundations_IDPublicNomination
import Definitions.Def_Foundations_SigmaPerfectPassive

/-! # Public views for the direct-game reduction
A direct attacker can invoke only the original verifier. Its repeated-game
embedding uses an auxiliary prover with constant messages. This makes all
auxiliary conversations publicly samplable without an HVZK hypothesis. -/
namespace Foundations.IDDirectPublicViews
open SigabaNeo Cslib IDHostCircuit
noncomputable def protocol (I : Impl ID.sig) : Impl ID.sig where
  machine i := ![I.machine ID.Alg.gen,GlueP.wordMP (encodeTuple [[],[]]),I.machine ID.Alg.verify1,
    GlueP.wordMP (encodeTuple [[]]),I.machine ID.Alg.verify2] i
  deterministic i hi := by
    fin_cases i <;> first | contradiction | exact I.deterministic _ hi
theorem keygen (d : ID.Params) (I : Impl ID.sig) : ID.gen d (protocol I)=ID.gen d I := rfl
theorem verifier (d : ID.Params) (I : Impl ID.sig) (h : ℕ) (vk : W) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws d I h vk keep g) : IDDirectBridge.Laws d (protocol I) h vk keep g :=
  ⟨law.verify1,law.verify2⟩
noncomputable def packet : Wire IDNativeOutput.raw :=
  tupleW [literal _ [],root _,literal _ []]
noncomputable def sampler (h : ℕ) :=
  ((GlueP.wordMP []).andThenLin (SigmaORView.coins h).M).andThenLin (packet.gate h).M
theorem sampled (h : ℕ) (x : W) : (sampler h).run x=(uniformWord h).map (fun c => encodeTuple [[],c,[]]) := by
  simp only [sampler,Machine.run_andThenLin,GlueP.run_wordMP,PMF.pure_bind,SigmaORView.coins_run]
  rw [←PMF.bind_pure_comp];apply Probability.PMF.bind_congr_on_support
  intro c hc
  let d : IDNativeOutput.raw.D h := ⟨c,(BitString.length_of_mem_support_uniformList hc).le⟩
  apply (packet.run h d).trans
  exact congrArg PMF.pure ((tuple_value _ h d).trans rfl)
theorem transcript (d : ID.Params) (I : Impl ID.sig) (h : ℕ) (vk sk : W) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws d I h vk keep g) :
    (sampler h).run (IDRelayGame.input d vk)=IDTranscript.transcript d (protocol I) vk sk := by
  have one : ID.prove1 d (protocol I) sk=PMF.pure ([],[]) := by
    unfold ID.prove1 out2 Impl.run
    rw [show (protocol I).machine ID.Alg.prove1=GlueP.wordMP (encodeTuple [[],[]]) from rfl,GlueP.run_wordMP,PMF.pure_map,PMF.pure_map]
    rw [show (ID.sig ID.Alg.prove1).outputs.length=[([]:W),[]].length from rfl,decodeTuple_encodeTuple];rfl
  have two (s c) : ID.prove2 d (protocol I) sk s c=PMF.pure [] :=
    RSATDF.MachAssembly.out1_of_run_pure _ _ _ _ _ rfl (GlueP.run_wordMP _ _)
  rw [sampled,IDTranscript.transcript,ID.honestRun,one,PMF.pure_bind,
    (verifier d I h vk keep g law).verify1,PMF.bind_map,PMF.map_bind]
  rw [←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro c _
  simp [Function.comp_def,two,PMF.map_comp]
  exact (PMF.map_const ..).symm
end Foundations.IDDirectPublicViews
