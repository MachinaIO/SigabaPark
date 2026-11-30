import Definitions.Def_Foundations_ParallelSessionMask
import Definitions.Def_Foundations_ParallelMessageTag

/-! Adaptive PMAC execution with one binary mask and native per-message block schedules. -/
namespace Foundations.ParallelAdaptiveExecution
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion HashComposeMachineView
open HashIndexedXor (positions)
open ParallelMACGame (Msg)
open ParallelMessageTag (address)

noncomputable def step {p L : ℕ} [NeZero p] (b : PRF.Params) (index : Fin L ↪ ZMod p) (k : ZMod p)
    (E : Machine) (f : Block b.inLen → Block b.outLen) (q : Msg p L) : PMF (Block b.outLen) :=
  let xs := (positions q).toList
  let e := fun j : Fin xs.length => address b.inLen index k (xs.get j)
  ((ParallelMessageTag.machine b xs.length e E).runWith (PRF.evalOracle b.inLen (PRF.applyFun f)) [] ()).map
    (fun z => PRF.wordFun b.outLen z.1)

theorem evaluation {p L : ℕ} [NeZero p] (b : PRF.Params) (index : Fin L ↪ ZMod p) (k : ZMod p)
    (E : Machine) (f : Block b.inLen → Block b.outLen) (g : Block b.outLen → Block b.outLen)
    (outer : ∀ y,E.run (PRF.funWord y)=PMF.pure (PRF.funWord (g y)))
    (a : Tree (Msg p L) (Block b.outLen)) :
    OracleComp.interpret (step b index k E f) a =
      PMF.pure (transcript (g ∘ ParallelMACGame.hash (f ∘ address b.inLen index k)) a).1 := by
  have eq : step b index k E f = fun q => PMF.pure (g (ParallelMACGame.hash (f ∘ address b.inLen index k) q)) := by
    funext q
    dsimp only [step]
    rw [(ParallelMessageTag.whole b index k q E f []).2.2,outer,PMF.pure_map,PMF.pure_map,PRF.wordFun_funWord]
  rw [eq]
  exact pure_run .. 

theorem session {K : Type} {p L : ℕ} [Fact p.Prime] (b : PRF.Params) (index : Fin L ↪ ZMod p) (t : ℕ)
    (F : PMF (Block b.inLen → Block b.outLen)) (G : PMF K) (g : K → Block b.outLen → Block b.outLen)
    (E : K → Machine)
    (outer : ∀ j y,(E j).run (PRF.funWord y)=PMF.pure (PRF.funWord (g j y)))
    (a : Tree (Msg p L) (Block b.outLen)) :
    let play := fun k : ZMod p => G.bind fun j => F.bind fun f => OracleComp.interpret (step b index k (E j) f) a
    |prob (ParallelSessionMask.sample t play) (·=true) -
      prob ((Probability.PMF.uniformOfFintype (ZMod p)).bind fun k =>
        G.bind fun j => F.map fun f => (transcript (g j ∘ ParallelMACGame.hash (f ∘ address b.inLen index k)) a).1) (·=true)| ≤
      (p:ℝ)/2^t := by
  dsimp only
  simp only [evaluation _ _ _ _ _ _ (outer _),←PMF.bind_pure_comp,Function.comp_def]
  exact ParallelSessionMask.distance .. 
end Foundations.ParallelAdaptiveExecution
