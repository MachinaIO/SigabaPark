import Definitions.Def_Foundations_ThresholdVESSSimSchedule
import Definitions.Def_Foundations_ThresholdGSSetupPrecision

/-! The modular tape consumes the public Chaum–Pedersen statements for the
encrypted bits and the recipient links. Its commitment coordinates encode
the full common-challenge simulation and its response fields. -/
namespace Foundations.ThresholdVESSSimLaw
open SigabaNeo Cslib Cslib.Probability.PMF ThresholdVESSSimSchedule ThresholdElGamalFull ThresholdVESSBitPlan
open ThresholdVESSSimBatch (bases)
open PrimeShamirTapeSchemes (pack)
variable {q N d k P : ℕ} [Fact q.Prime] [NeZero P]
variable (H : Subgroup (ZMod P)ˣ) [Module (ZMod q) (Additive H)]
abbrev Element (P : ℕ) [NeZero P] := (ZMod P)ˣ
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q) (B : Board (Additive H) N k d)

noncomputable def coordAt (i : Fin (count (Coord N d))) : Coord N d := (idx _).symm i
noncomputable def baseAt (first : Bool) (i : Fin (count (Coord N d))) : Element P :=
  let (h,b) := coordAt i
  let y := statement g pk x B h
  (if first then leftBase g y b else rightBase y b).toMul.val
noncomputable def input (w b : ℕ) (c : ZMod q) :=
  encodeTuple [SigabaNeo.Lattices.Algo.toBits b c.val,bases w (baseAt H g pk x B true),bases w (baseAt H g pk x B false)]

def transcript (c : ZMod q) (r : Coin N d → ZMod q) : ThresholdVESSSigma.Transcript (Additive H) q N d :=
  (fun ij => ElGamalBitCoins.simulate g (bitStatement pk B ij.1 ij.2) c (fun l => r (.inl (ij,l))),
   fun i => (commitment g (link pk x B i) (r (.inr i)) c,r (.inr i)))
def scalarAt (V : ThresholdVESSSigma.Transcript (Additive H) q N d) : Coin N d → ZMod q
  | .inl (ij,j) => ![(V.1 ij).2.1,(V.1 ij).2.2.1,(V.1 ij).2.2.2] j
  | .inr i => (V.2 i).2
def pairAt (V : ThresholdVESSSigma.Transcript (Additive H) q N d) : Branch N d → Additive H × Additive H
  | .inl (ij,false) => (V.1 ij).1.1
  | .inl (ij,true) => (V.1 ij).1.2
  | .inr i => (V.2 i).1

noncomputable def output (w b : ℕ) (c : ZMod q) (V : ThresholdVESSSigma.Transcript (Additive H) q N d) :=
  encodeTuple [encodeTuple (List.ofFn fun i : Fin (count (Coord N d)) =>
    ThresholdRSAUnitTape.word w (coord (pairAt H V (coordAt i).1) (coordAt i).2).toMul.val),
    pack b (fun i : Fin (count (Slot N d)) => Sum.elim (scalarAt H V) (fun j => -challenge c (scalarAt H V) j) ((idx _).symm i)),
    bases w (baseAt H g pk x B true),bases w (baseAt H g pk x B false)]

theorem execution (w b t : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b) (c : ZMod q) :
    (machine q P N d w b t).run (input H g pk x B w b c)=
      (LinearSigma.draws q t (count (Coin N d))).map (fun r =>
        output H g pk x B w b c (transcript H g pk x B c (r ∘ idx _))) := by
  rw [machine,input,ThresholdVESSSimBatch.run w b t hw hn hb]
  apply congrArg (fun f => (LinearSigma.draws q t (count (Coin N d))).map f)
  funext r
  let R : Coin N d → ZMod q := r ∘ idx _
  let V := transcript H g pk x B c R
  have hr : scalarAt H V=R := by
    funext a;rcases a with ⟨ij,j⟩|i
    · fin_cases j <;> rfl
    · rfl
  have pair (j : Branch N d) : pairAt H V j=commitment g (statement g pk x B j) (R (response j)) (challenge c R j) := by
    rcases j with ⟨ij,z⟩|i
    · cases z <;> rfl
    · rfl
  change encodeTuple [_,_,_,_]=encodeTuple [_,pack b (fun i => Sum.elim (scalarAt H V) _ ((idx _).symm i)),_,_]
  rw [hr]
  congr 2
  · apply congrArg encodeTuple
    apply congrArg List.ofFn
    funext i
    apply congrArg (ThresholdRSAUnitTape.word w)
    let j := coordAt i
    change power _ (PrimeShamirWords.eval (formAt (posAt i)) c r)*power _ (PrimeShamirWords.eval (formAt (negAt i)) c r)=(coord (pairAt H V j.1) j.2).toMul.val
    rw [pair,powers H]
    simp [baseAt,j,posAt,negAt,coordAt,formAt,values,R]
  · apply congrArg (fun z => z::[bases w (baseAt H g pk x B true),bases w (baseAt H g pk x B false)]);apply congrArg (pack b);funext i;exact values c r _

end Foundations.ThresholdVESSSimLaw
