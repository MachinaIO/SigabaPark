import Definitions.Def_Foundations_BonehBoyenCertifiedVerifier

open Foundations Foundations.BonehBoyen Foundations.BonehBoyen.CertifiedVerifier
open SigabaNeo Cslib Pairing PuncturedPoints CertifiedOutput
open ThresholdBLSTwistCurve (generator raw)

theorem solution (P : CP) (p : IBE.Params) (C : BonehFranklin.Components) (b : Bool) (A : Machine 3)
    (E : BonehFranklin.StoppedEvent.Summary → Prop) (legal : ∀ t, E t → ∃ i, BonehFranklin.StoppedEvent.selected b t=some i) :
    prob (BonehFranklin.RealGuess.real P p C b A) (fun z => z.2.stopped=false ∧ E (BonehFranklin.StoppedEvent.view z)) =
      prob (BonehFranklin.privacyExp P.val p C b A) (fun t => E (BonehFranklin.StoppedEvent.nativeView t)) / (A.time+1 : ℕ) :=
  Foundations.BonehBoyen.CertifiedVerifier.privacy P p C b A E legal
