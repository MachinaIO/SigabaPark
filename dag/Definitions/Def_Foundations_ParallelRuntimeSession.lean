import Definitions.Def_Foundations_ParallelRuntimeTag

/-! The runtime PMAC evaluator processes adaptive requests under a single sampled mask. -/
namespace Foundations.ParallelRuntimeSession
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion HashComposeMachineView
open HashIndexedXor (positions)
open ParallelMACGame (Msg)
open ParallelMessageTag (address)
open ParallelRuntimeTag (packet)

noncomputable def play {p L : ℕ} [NeZero p] (w n : ℕ) (index : Fin L ↪ ZMod p) (k : ZMod p)
    (H E : Machine) (a : Tree (Msg p L) (Block n)) :=
  OracleComp.interpret (fun q : Msg p L =>
    ((ParallelRuntimeTag.machine w n p k.val L H E).run ((positions q).toList.flatMap (packet w index))).map
      (PRF.wordFun n)) a

theorem exact_game {p L : ℕ} [NeZero p] (w n : ℕ) (hw : 0<w) (room : 2*p≤2^w)
    (index : Fin L ↪ ZMod p) (k : ZMod p) (H E : Machine) (f : Block w → Block n) (g : Block n → Block n)
    (hashLaw : ∀ y,H.run y=PMF.pure (PRF.funWord (f (PRF.wordFun w y))))
    (outer : ∀ y,E.run (PRF.funWord y)=PMF.pure (PRF.funWord (g y)))
    (a : Tree (Msg p L) (Block n)) :
    play w n index k H E a=PMF.pure (transcript (g ∘ ParallelMACGame.hash (f ∘ address w index k)) a).1 := by
  unfold play
  simp_rw [ParallelRuntimeTag.law w n hw room index k H E f g hashLaw outer,PMF.pure_map,PRF.wordFun_funWord]
  exact pure_run .. 

theorem sampling {p L : ℕ} [Fact p.Prime] (t w n : ℕ) (hw : 0<w) (room : 2*p≤2^w)
    (index : Fin L ↪ ZMod p) (H E : Machine) (f : Block w → Block n) (g : Block n → Block n)
    (hashLaw : ∀ y,H.run y=PMF.pure (PRF.funWord (f (PRF.wordFun w y))))
    (outer : ∀ y,E.run (PRF.funWord y)=PMF.pure (PRF.funWord (g y)))
    (a : Tree (Msg p L) (Block n)) :
    let draw := BonehBoyen.Sampler.machine p t 0
    let game := (draw.run []).bind (ParallelMaskDraw.resume fun k => play w n index k H E a)
    let ideal := (Probability.PMF.uniformOfFintype (ZMod p)).map fun k =>
      (transcript (g ∘ ParallelMACGame.hash (f ∘ address w index k)) a).1
    draw.cost≤BonehBoyen.Sampler.costBound p t 0 ∧
      |prob game (·=true)-prob ideal (·=true)|≤(p:ℝ)/2^t := by
  have h := ParallelMaskDraw.law (p:=p) t 0 [] (by simp) (fun k => play w n index k H E a)
  refine ⟨h.1,?_⟩
  rw [h.2]
  have bound := ParallelSessionMask.distance t (fun k => play w n index k H E a)
  simpa only [exact_game w n hw room index _ H E f g hashLaw outer,←PMF.bind_pure_comp,Function.comp_def] using bound
end Foundations.ParallelRuntimeSession
