import Definitions.Def_Foundations_Impl_GenericThresholdDec_Bounds
import Definitions.Def_Foundations_Impl_GenericThresholdSig_BlameCost

/-! # Encrypt the ordered list of component jobs with independent base coins -/
namespace Foundations.GenericThresholdDec.EncryptBatch
open SigabaNeo
open GenericThresholdSig (Word)

noncomputable def args (p : ThresholdDec.Params) (b : PKE.Params) (pk d w : Word) :=
  List.ofFn (fun i : Fin p.n => encodeTuple [PKE.paramsWord b,Threshold.share p.n pk (i+1),
    encodeTuple [d,Threshold.share p.n w (i+1)]])

noncomputable def machine (p : ThresholdDec.Params) (E : Impl PKE.sig) (L : ℕ) :=
  GenericThresholdSig.MapTape.applyAll (Wires.decoded (E.machine PKE.Alg.enc))
    (Wires.emitM false (p.n*(2*PKE.cost E+1))) L p.n

theorem machine_run (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig) (pk d w : Word)
    (L : ℕ) (hl : (encodeTuple (args p b pk d w)).length ≤ L) :
    (machine p E L).run (encodeTuple (args p b pk d w)) =
      (components p b E pk d w).map (fun cs => encodeTuple [encodeTuple cs]) := by
  let M := Wires.decoded (E.machine PKE.Alg.enc)
  have he (k m : Word) : M.run (encodeTuple [PKE.paramsWord b,k,m]) = PKE.enc b E k m := by
    rw [show M.run _ = _ from Wires.decoded_run _ _]
    unfold PKE.enc out1 Impl.run; rw [PMF.map_comp]; rfl
  let xs := args p b pk d w
  have hn : xs.length = p.n := by simp [xs,args]
  have hm : Threshold.seqPMF (xs.map M.run) = components p b E pk d w := by
    unfold components
    congr 1
    apply List.ext_getElem
    · simp [hn]
    · intro i h1 h2; simp [xs,args,he]
  unfold machine
  conv_lhs => arg 1; rw [← hn]
  rw [GenericThresholdSig.MapTape.applyAll_run M _ xs L hl,hm,← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro cs hc
  have h := Bounds.component_bounds p b E pk d w hc
  have hb := GenericThresholdSig.PackTape.tuple_len id cs (PKE.cost E) h.2
  simp only [List.map_id,h.1] at hb
  exact Wires.emit_run false _ _ (by simpa [hn] using hb)

end Foundations.GenericThresholdDec.EncryptBatch
