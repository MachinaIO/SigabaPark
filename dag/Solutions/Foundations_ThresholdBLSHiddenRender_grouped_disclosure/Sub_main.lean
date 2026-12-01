import Definitions.Def_Foundations_ThresholdBLSHiddenRender

namespace Foundations.ThresholdBLSHiddenRender
open NumberKit SigabaNeo SigabaNeo.Tape.Prog Cslib Turing ThresholdBLSHiddenGroupTape
open ThresholdBLSSelection ThresholdBLSGroupReply ThresholdBLSLinear

theorem _root_.solution {n R : ℕ} (counts : Fin n → ℕ) (N w : ℕ) (hn : n≤N) (hr : (order counts).length≤R)
    (ys : Fin R → W) (v : Row counts → W) (hide : Row counts → Bool) (hw : ∀ j,(ys j).length=w)
    (live : ∀ j : Fin (order counts).length,ys (Fin.castLE hr j)=v (row counts j)) :
    (machine (2*w+1) N R).run (encodeTuple [ThresholdBLSRuntimeGroups.schedule (List.ofFn counts),
      encodeTuple (List.ofFn ys),(order counts).map hide])=
      PMF.pure (ThresholdBLSSelection.grouped counts (fun j => if hide j then [] else v j)) := by
  apply Foundations.ThresholdBLSHiddenRender.selected <;> assumption
end Foundations.ThresholdBLSHiddenRender
