import Definitions.Def_Foundations_AKECertSigningRelay

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open AKEPartner AKEOneFlows AKEOneSessions AKECAOracle AKECertJournalPort
open MultiTapeTM (frame)
open AKECertSigningRelay

theorem Foundations.AKE.ca_native_registration_signing (g : Config) (pk sk : W) (Q B : ℕ) (u : Public) (j : Journal)
    (width : (payload u).length≤Q) (space : (journal j).length≤B) (ok : Signature.IsMsg g.a (payload u)) :
    Relay.FwdRuns (AKENativeCA.ports g pk sk) (routine 0 Q (g.CA.machine Signature.Alg.sign).time B)
      (Inline.layout (m:=3) (payload u) [] (journal j))
      (fun remote => (Signature.sign g.a g.CA sk (payload u)).map (fun tag =>
        (Inline.layout (payload u) (certWord ⟨u,tag⟩) (journal (j++[(payload u,tag)])),remote++[(payload u,tag)]))) := by
  exact AKECertSigningRelay.registration g pk sk Q B u j width space ok
