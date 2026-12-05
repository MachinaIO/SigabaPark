import Definitions.Def_Foundations_FSBankFork

open Foundations
open Cslib SigabaNeo ROM SigmaProtocol SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM Probability
open FSSignatureReplay
open Foundations.FSBankFork

theorem solution  {r ℓ : ℕ} {β : Type} (S B G : Machine) (x : Word) (D : PMF Word)
    (Q : PMF β) (pre : Word → Word) (decode : Word → β)
    (alg : Word → β → FSPhysicalFork.V r ℓ → FSPhysicalFork.Row r)
    (first : S.run x = D.map pre)
    (bank : ∀ c ∈ D.support,(B.run (pre c)).map decode=Q)
    (ready : ∀ c ∈ D.support,∀ s ∈ (B.run (pre c)).support,
        FSPhysicalFork.Ready G (fun raw => alg c (decode raw)) s) :
    (S.andThenLin (pipeline B G r ℓ)).run x=D.bind (fun c => Q.bind
      (fun b => (Forking.fork (PMF.pure b) (alg c)).map FSPhysicalFork.extracted)) := by
  apply FSBankFork.reduction <;> assumption
