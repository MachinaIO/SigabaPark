import Definitions.Def_Foundations_Impl_GenericThresholdDecC_CanonicalMachine
import Definitions.Def_Foundations_Impl_GenericThresholdDec_Laws
import Definitions.Def_Foundations_Impl_GenericThresholdDec_Cost

/-! # Base PKE adapter and its exact chosen-ciphertext game

The AD check follows canonical PKE decryption on every raw base return.
Setup and encryption use the original base machines. The canonical PKE
has exactly the same CCA oracle and experiment as the given PKE.
-/
namespace Foundations.GenericThresholdDecC
open SigabaNeo
open GenericThresholdSig (Word)

noncomputable def baseDec (b : PKE.Params) (E : Impl PKE.sig) :=
  let D := GenericThresholdDec.Wires.decoded (E.machine PKE.Alg.dec)
  D.andThenLin (CanonicalMachine.machine b D.time)

noncomputable def base (b : PKE.Params) (E : Impl PKE.sig) : Impl PKE.sig where
  machine i := if i=PKE.Alg.dec then baseDec b E else E.machine i
  deterministic := by
    intro i h
    split_ifs with hi
    · subst i
      apply Carry.deterministic_andThenLin _ _ (GenericThresholdDec.MachineBounds.det_decoded _ (E.deterministic _ (by decide)))
      exact CanonicalMachine.deterministic _ _
    · exact E.deterministic i h

theorem base_gen (b : PKE.Params) (E : Impl PKE.sig) : PKE.keyGen b (base b E) = PKE.keyGen b E := rfl
theorem base_enc (b : PKE.Params) (E : Impl PKE.sig) (k m : Word) :
    PKE.enc b (base b E) k m = PKE.enc b E k m := rfl

theorem base_dec (b : PKE.Params) (E : Impl PKE.sig) (k c : Word) :
    PKE.dec b (base b E) k c = (PKE.dec b E k c).map (canonical b) := by
  let x := encodeTuple [PKE.paramsWord b,k,c]
  let D := GenericThresholdDec.Wires.decoded (E.machine PKE.Alg.dec)
  have he : D.run x = PKE.dec b E k c := by
    rw [show D.run x = _ from GenericThresholdDec.Wires.decoded_run _ _]
    unfold PKE.dec out1 Impl.run;rw [PMF.map_comp];rfl
  have hr : (baseDec b E).run x = (D.run x).map (fun w => encodeTuple [canonical b w]) := by
    rw [baseDec,Machine.run_andThenLin,← PMF.bind_pure_comp]
    apply Cslib.Probability.PMF.bind_congr_on_support
    exact fun w hw => CanonicalMachine.run_machine b D.time w (MLoop.length_le_time_of_mem_run D x w hw)
  change (((baseDec b E).run x).map (decodeTuple 1)).map _ = _
  rw [hr,he,PMF.map_comp,PMF.map_comp]
  congr 1; funext w
  change (decodeTuple 1 (encodeTuple [canonical b w])).getD 0 [] = _
  rw [show 1 = [canonical b w].length from rfl,decodeTuple_encodeTuple];rfl

theorem base_correct (b : PKE.Params) (E : Impl PKE.sig) (h : PKE.Correct b E) : PKE.Correct b (base b E) := by
  intro pk sk m hk hm
  have hh := h pk sk m hk hm
  rw [base_enc,show PKE.dec b (base b E) sk = (fun c => (PKE.dec b E sk c).map (canonical b)) from funext (base_dec b E sk),← PMF.map_bind]
  have he : (PKE.enc b E pk m).bind (PKE.dec b E sk) = PMF.pure (PKE.encResult (some m)) := by
    apply PMF.ext; intro x
    by_cases hx : x=PKE.encResult (some m)
    · subst x;simpa using hh
    · rw [PMF.pure_apply_of_ne _ _ hx]; apply (PMF.apply_eq_zero_iff ..).mpr
      rw [(PMF.apply_eq_one_iff ..).mp hh];exact hx
  rw [he,PMF.pure_map]
  simp [canonical,PKE.decodeResult_encResult_some b m hm]

theorem base_oracle (b : PKE.Params) (E : Impl PKE.sig) (bit : Bool) (pk sk : Word) :
    PKE.ccaOracle b (base b E) false bit pk sk = PKE.ccaOracle b E false bit pk sk := by
  funext q cs
  unfold PKE.ccaOracle
  split
  · rfl
  · split
    · rfl
    · rw [base_dec,PMF.map_comp]
      congr 1;funext w
      exact congrArg (fun z => (z,cs)) (canonical_idem b w)

theorem base_security (b : PKE.Params) (E : Impl PKE.sig) :
    PKE.CCASecure b (base b E) ↔ PKE.CCASecure b E := by
  simp only [PKE.CCASecure,PKE.ccaExp,base_gen,base_oracle]

end Foundations.GenericThresholdDecC
