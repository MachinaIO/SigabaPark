import Definitions.Def_Foundations_ThresholdGSInternalSetup
import Definitions.Def_Foundations_ThresholdReductionSetupTape

/-! Error of the complete encoded GS setup under arbitrary subsequent
adaptive processing. Each coefficient is sampled once at setup. -/
namespace Foundations.ThresholdGSSetupPrecision
open SigabaNeo Cslib Probability Cslib.Probability.PMF Cslib.Crypto.Protocols.SecretSharing
open ThresholdGSInternalSetup ThresholdElGamalFull
open scoped ENNReal
variable {q N m P : ℕ} [Fact q.Prime] [NeZero P]
variable (p : Shamir.Params (ZMod q) (Fin N)) (L : Finset (Fin N)) (num : Fin m ≃ L)

theorem close {β : Type} (w b t : ℕ) (hw : P<2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (g pk : (ZMod P)ˣ) (hg : g^q=1) (hL : L.card=p.threshold) (a : ZMod q)
    (cont : List Bool → PMF β) :
    CloseTo (((machine p L num w b t g).run (encodeTuple [ThresholdRSAUnitTape.word w pk])).bind cont)
      (((uniformOfFintype (Shamir.Randomness p)).map fun r =>
        initial p L num w b g pk (fun j => Shamir.share p r a j)).bind cont)
      (p.threshold*((q:ℝ≥0∞)/2^t)) := by
  rw [run p L num w b t hw hn hb g pk hg]
  let view (z : ZMod q) (r : Shamir.Randomness p) := fun j : L => Shamir.share p r z j
  have eq := Shamir.view_indist_of_tailSampler p (Shamir.uniformTailSampler p) L
    (show ¬Shamir.authorized p L by unfold Shamir.authorized;omega) 0 a
  change (uniformOfFintype (Shamir.Randomness p)).map (view 0)=(uniformOfFintype _).map (view a) at eq
  have h := ((ThresholdReductionSetupTape.draws_close (q:=q) t p.threshold).map (view 0)).map
    (initial p L num w b g pk)
  rw [eq] at h
  simpa only [PMF.map_comp,Function.comp_def,view] using h.bind_left cont

end Foundations.ThresholdGSSetupPrecision
