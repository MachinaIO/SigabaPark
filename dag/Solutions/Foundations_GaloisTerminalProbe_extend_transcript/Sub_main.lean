import Definitions.Def_Foundations_GaloisTerminalProbe

open Foundations SigabaNeo Cslib Probability.PMF GaloisUsedVerification GaloisVariableTranscript GaloisLaneSecurity GaloisLaneCoupling GaloisShortLane GaloisLaneRisk GaloisHashedIV
open GaloisPRFObserver (observed)
open GaloisTerminalProbe

theorem solution {t L : ℕ} (Q n : ℕ) (ask : Policy t L) (send : History t → Try t)
    (fill : History t → NonceBytes) (serve : Source t) (l : History t) (eq : l.length+n=Q) :
    full (augment Q ask send fill) serve (n+1) l=
    (full ask serve n l).bind (fun h =>
      let z := choose (L:=L) send fill h
      (serve z.1 z.2.val).map fun y => (z.1,y)::h) := by
  exact GaloisTerminalProbe.append_round Q n ask send fill serve l eq
