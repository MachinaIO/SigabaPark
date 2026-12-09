import Definitions.Def_Foundations_AKEHSMInstruction

open Foundations
open SigabaNeo Cslib AKEPartner AKEHSMPrequery
open AKEHSMInstruction

theorem Foundations.AKE.hsm_plaintext_retaining_risk {α : Type} (p : PKE.Params) (I : Impl PKE.sig) (four : Bool) (error : W) (ε : ENNReal)
    (strong : Strong p I error ε) (l : Log) (clean : l.bad=false) (u : Cmd α) :
    (watched p I four error l u).toOuterMeasure {r | r.2.bad=true}≤l.seen.card*ε := by
  exact AKEHSMInstruction.risk p I four error ε strong l clean u
