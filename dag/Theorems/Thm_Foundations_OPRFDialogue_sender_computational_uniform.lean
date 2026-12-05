import Definitions.Def_Foundations_OPRFSenderComposition

open SigabaNeo Cslib Foundations Foundations.OPRFDialogue Foundations.AdaptiveOTSessions Foundations.OTProtocolSessions Foundations.OTMaliciousSender

/-- A computational correct-or-random guarantee for the joint view and key yields adaptive sender simulation for a bounded delivery machine, with a per-session ciphertext-integrity loss. -/
theorem Foundations.OPRFDialogue.sender_computational_uniform : ∃ K e : ℕ,∀ (s : ℕ) (i : Instance) (p : Cipher.Params) (I : Impl AE.sig)
    (key : Word → Word) (choices : Word → PMF (Word × Bool)) (ct : Word → Word)
    (advance : Word × Option Word → PMF Word) (L : ℕ),
    bounded i → AE.CISecure p I → (∀ v,(ct v).length≤L) →
    (∀ v k,i.finish.run (pair (v,k))=((AE.dec p I k (ct v)).map (fun r => (v,result p r))).bind advance) →
    (∀ x : Word,x.length≤ i.B → ∀ D : Machine,IndistBits s D.cost (D.acceptProb (jointView i x))
      (D.acceptProb (substituted p key choices x))) →
    ∀ x : Word,x.length≤ i.B →
    |i.test.acceptProb (sessions (processed i).run i.sessions x)-
      i.test.acceptProb (sessions (fun a => (ideal p I (key a) ct (choices a)).bind advance) i.sessions x)|≤
      i.sessions*Real.sqrt ((K*(size i+1)^e : ℕ)/(2:ℝ)^s)+i.sessions*((forgeryCost L : ℝ)/2^p.secBits) := by
  sorry
