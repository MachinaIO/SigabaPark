import Definitions.Def_Foundations_RepeatedID

open Cslib Foundations Foundations.SigmaIdentification Foundations.SigmaCompose Foundations.SigmaImpersonation Foundations.RepeatedID Cslib.Crypto.Protocols.SigmaProtocol
variable {C X Y T Z S : Type} [Fintype C] [Nonempty C] [DecidableEq C]
variable (P : Protocol C X Y T Z) (keys : PMF (X × Y)) (Q : ℕ) (start : Y → Views C T Z Q → PMF S)

/-- Lemma 19.17. The public-key forker receives simulated views and extracts a valid witness with probability at least epsilon squared over r minus epsilon over N. -/
theorem solution (hs : P.Sound) (hz : P.HVZK) (valid : ∀ k∈keys.support,P.rel k.1 k.2)
    {r : ℕ} (A : Adversary C Y T Z S r) :
    let ε := (Probability.Forking.accept (initial keys Q start (fun k => (asSigma P).conversation k.1 k.2))
      (run P A) true).toReal
    let coins := (keys.map Prod.snd).bind fun y => (publicStart P Q start y).map (y,·)
    let extracted := (Probability.Forking.fork coins (run P A)).map (recover (r:=r) P)
    ε^2/r - ε/Fintype.card C ≤ (extracted.map (win P) true).toReal := by
  exact tight_eavesdrop P keys Q start hs hz valid A
