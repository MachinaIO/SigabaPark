import Definitions.Def_Foundations_GQIdentificationGame
/-! # A native direct identification reduction with public-key postprocessing
A supplied witness extractor receives both recorded challenge/response pairs
and the public key. Its special-soundness law is quantified over every common
commitment. This interface applies when the extractor can compute its answer
from the two responses without rereading the commitment. -/
namespace Foundations.IDDirectWitness
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot RSAHashStages RSAHashWires IDDirectBridge
noncomputable def machine (p : ID.Params) (w h : ℕ) (A : Machine 3) (E : Machine) :=
  (seq (routeN w [] (tuple [.input])) (seq (save [w] (.reg 0) (SigmaParallel.stage (GQDirectTape.replay p w h A)))
    (SigmaParallel.stage E))).M
theorem run (p : ID.Params) (h : ℕ) (A : Machine 3) (E : Machine) (vk : W) :
    (machine p vk.length h A E).run vk=((GQDirectTape.replay p vk.length h A).run vk).bind
      (fun o => E.run (encodeTuple [o,vk])) := by
  have r := routing vk.length [] (tuple [.input]) vk rfl
  have enc : (routeN vk.length [] (tuple [.input])).M.run vk=PMF.pure (encodeTuple [vk]) := by
    simpa [routeN,eval] using r
  have s := GQTape.save_law [vk.length] (.reg 0) (SigmaParallel.stage (GQDirectTape.replay p vk.length h A)) [vk] rfl
  rw [machine,followed _ _ _ _ enc,ShamirRoot.seq,Machine.run_andThenLin,s,PMF.bind_map];rfl

theorem direct {J : Type} [Fintype J] (p : ID.Params) (I : Impl ID.sig) (w h : ℕ)
    (D : PMF J) (key : J → W × W) (gen : ID.gen p I=D.map key)
    (wide : ∀ j,(key j).1.length=w) (keep : W → W) (good : W → W → W → W → Prop)
    (hl : ∀ j,Laws p I h (key j).1 keep (good (key j).1))
    (E : Machine) (valid : W → W → Bool) (A : Machine 3)
    (extract : ∀ j u c z d t,good (key j).1 u c z → good (key j).1 u d t → c≠d →
      ((E.run (encodeTuple [encodeTuple [encodeTuple [c,z],encodeTuple [d,t]],(key j).1])).map (valid (key j).1)) true=1) :
    let ε := prob (ID.exp p I ID.Attack.direct A) (fun o => o.2.won=true)
    ε^2-ε/2^h≤((D.bind fun j => ((machine p w h A E).run (key j).1).map (valid (key j).1)) true).toReal := by
  let real := fun j => win p I (key j).1 (key j).2 A
  let atk := fun j => ((machine p w h A E).run (key j).1).map (valid (key j).1)
  have pt (j : J) : (real j true).toReal^2-(real j true).toReal/2^h≤(atk j true).toReal := by
    let vk := (key j).1
    let F := fun o => (E.run (encodeTuple [o,vk])).map (valid vk)
    have eq : atk j=feed p h A vk F := by
      unfold atk;rw [←wide j,run,PMF.map_bind];rfl
    rw [eq]
    exact (fork_bound p I vk (key j).2 h keep _ (hl j) A).trans
      (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
        (transfer p I vk (key j).2 h keep _ (hl j) A F (extract j)))
  have eq : (ID.exp p I ID.Attack.direct A).map (fun o => o.2.won)=D.bind real := by
    unfold ID.exp;rw [gen,PMF.bind_map,PMF.map_bind];rfl
  have pp : prob (ID.exp p I ID.Attack.direct A) (fun o => o.2.won=true)=((D.bind real) true).toReal := by
    rw [←eq];unfold prob;rw [Split.map_apply_true]
  dsimp only
  rw [pp];exact GQProverGame.average D real atk h pt
end Foundations.IDDirectWitness
