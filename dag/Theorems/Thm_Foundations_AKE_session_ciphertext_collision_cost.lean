import Definitions.Def_Foundations_AKECipherCollision

open Foundations
open SigabaNeo Cslib AKEPartner
open AKECipherCollision

theorem Foundations.AKE.session_ciphertext_collision_cost (g : AKEOneFlows.Config) (A : Machine 7)
    (domain : AKEClockDomains.Covers g.e.msgLens (AKEClockDomains.plaintextBound g A.time))
    (k id : W) (hk : k.length=g.keyLen) (hi : id.length≤A.time)
    (correct : PKE.Correct g.e g.E) (secure : PKE.CCASecure g.e g.E) :
    let x := encodeTuple [k,id]
    (2:ℝ)^g.e.secBits*(prob (pairs g.e g.E x x) (fun z => z.1=z.2))^2 ≤
      (9*HashExtensionProbe.budget (4*x.length+2) (g.E.machine PKE.Alg.enc).time : ℕ) := by
  sorry
