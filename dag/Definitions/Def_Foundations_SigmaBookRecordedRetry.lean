import Definitions.Def_Foundations_SigmaBookRecordWord

namespace Foundations.SigmaBookRecordedRetry
open SigabaNeo Cslib IDNamedFork SigmaReplayTapeLayout SigmaBookReplay SigmaBookBitmap SigmaBookRecordTapes
private theorem collect {X Y Z O : Type} (C : PMF X) (V : PMF Y) (pair : X → Y → Z) (F : Z → PMF O) (out : X → Y → O)
    (law : ∀ c∈C.support,∀ v∈V.support,F (pair c v)=PMF.pure (out c v)) :
    ((C.bind fun c => V.map (pair c)).bind F)=(C.bind fun c => V.map (out c)) := by
  rw [PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  rw [PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  exact law c hc
theorem run (A : Machine 1) (x b pre : List Bool) (i : Lengths) (B h : ℕ)
    (hb : b.length=i.coinsBefore) (hp : pre.length=i.challengesBefore)
    (allBits : i.challengesBefore+i.challengesAfter=B*h)
    (wire : ∀ (c v : List Bool),c.length=i.coinsAfter → v.length=i.challengesAfter →
       B≤(evaluate A x (b++c) (splitTape B h (pre++v))).1.length) :
    (recorder A x i B h).run (b++pre)=
      (uniformWord i.coinsAfter).bind fun c => (uniformWord i.challengesAfter).map fun v =>
        (evaluate A x (b++c) (splitTape B h (pre++v))).1.take B := by
  let F := (bitmap A x (i.coinsBefore+i.coinsAfter) B h).run
  let pair := fun (c v : List Bool) => encodeTuple [b++c,pre++v]
  let out := fun (c v : List Bool) => (evaluate A x (b++c) (splitTape B h (pre++v))).1.take B
  refine (Machine.run_andThenLin (sampler i).M (bitmap A x (i.coinsBefore+i.coinsAfter) B h) (b++pre)).trans ?_
  refine (congrArg (fun D : PMF (List Bool) => D.bind F) (SigmaBookReplay.execution i b pre hb hp)).trans ?_
  apply collect (uniformWord i.coinsAfter) (uniformWord i.challengesAfter) pair F out
  intro c hc v hv
  have cl := BitString.length_of_mem_support_uniformList hc
  have vl := BitString.length_of_mem_support_uniformList hv
  have w := wire c v cl vl
  exact SigmaBookRecordWord.onWord A x (b++c) (pre++v) (i.coinsBefore+i.coinsAfter) B h
    (List.length_append.trans (congrArg₂ Nat.add hb cl)) ((List.length_append.trans (congrArg₂ Nat.add hp vl)).trans allBits) w
end Foundations.SigmaBookRecordedRetry
