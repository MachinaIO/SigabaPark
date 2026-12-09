import Definitions.Def_Foundations_RepeatedID

open Cslib Foundations Foundations.SigmaIdentification Foundations.SigmaCompose Foundations.SigmaImpersonation Foundations.RepeatedID Cslib.Crypto.Protocols.SigmaProtocol
variable {C X Y T Z S : Type} [Fintype C] [Nonempty C] [DecidableEq C]
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G] (ι : C ↪ ZMod q) (g : G)

/-- Lemma 19.8. Forking the same Schnorr impersonator on a shared prefix recovers a discrete logarithm with the tight repeated-game probability. -/
theorem Foundations.RepeatedID.schnorr_fork_bound {r : ℕ} (Q : ℕ) (start : G → Views C G (ZMod q) Q → PMF S)
    (A : Adversary C G G (ZMod q) S r) :
    let P := schnorrP ι g
    let keys := schnorrKeyGen g
    let ε := (Probability.Forking.accept (initial keys Q start (fun k => (asSigma P).conversation k.1 k.2))
      (run P A) true).toReal
    let coins := (keys.map Prod.snd).bind fun y => (publicStart P Q start y).map (y,·)
    let logs := (Probability.Forking.fork coins (run P A)).map (recover (r:=r) P)
    ε^2/r - ε/Fintype.card C ≤ (logs.map (win P) true).toReal := by
  sorry
