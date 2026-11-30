import Definitions.Def_Foundations_OTProtocolSessions

open SigabaNeo Cslib Foundations Foundations.AdaptiveOTSessions Foundations.OTProtocolSessions Foundations.OTMaliciousSender
open scoped ENNReal

/-- A joint correct-or-random guarantee on the machine transcript and receiver key and ciphertext integrity give an adaptive simulation bound for the decrypted sessions. -/
theorem Foundations.OTProtocolSessions.malicious_sender {X : Type} (R : Receiver) (S : Sender)
    (index aux key : X → List Bool) (p : Cipher.Params) (I : Impl AE.sig) (hi : AE.CISecure p I)
    (ct : X → List Bool → List Bool) (L : ℕ) (hl : ∀ x v,(ct x v).length≤L)
    (choices : X → PMF (List Bool × Bool)) (ε : ℝ≥0∞)
    (hs : ∀ x, Probability.CloseTo (transcript R S (index x) (aux x))
      ((keyLaw p (key x) (choices x)).map erase) ε)
    (advance : X → List Bool × Option (List Bool) → PMF X) (T : ℕ) (x : X) :
    Probability.CloseTo
      (sessions (fun x => ((transcript R S (index x) (aux x)).bind (decrypt p I (ct x))).bind (advance x)) T x)
      (sessions (fun x => (ideal p I (key x) (ct x) (choices x)).bind (advance x)) T x)
      (T*(ε+failure p L)) := by
  sorry
