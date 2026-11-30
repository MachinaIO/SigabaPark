import Definitions.Def_Foundations_AdaptiveOTSessions

open SigabaNeo Cslib Foundations Foundations.AdaptiveOTSessions
open scoped ENNReal

theorem solution {n : ℕ} (p : Cipher.Params) (I : Impl AE.sig) (hc : AE.Correct p I)
    (key msg : Fin n → W) (get : Fin n → PMF W)
    (hk : ∀ i, (key i).length=p.keyLen) (hm : ∀ i, Cipher.IsMsg p (msg i))
    (ho : ∀ i, get i=PMF.pure (key i)) {X : Type}
    (request : (Fin n → W) → X → PMF (Fin n)) (advance : X → Fin n → W → X) (t : ℕ) (x : X) :
    (publish p I key msg).bind (fun db => play (request db) (lookup p I get db) advance t x) =
    (publish p I key msg).bind (fun db => play (request db) (fun i => PMF.pure (msg i)) advance t x) := by
  exact Foundations.AdaptiveOTSessions.correct_adaptive p I hc key msg get hk hm ho request advance t x
