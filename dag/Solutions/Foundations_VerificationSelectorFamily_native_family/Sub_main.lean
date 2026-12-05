import Definitions.Def_Foundations_VerificationSelectorFamily

set_option maxHeartbeats 1200000
set_option maxRecDepth 2000
open Foundations
open SigabaNeo Cslib Turing
open VerificationReplay (W)
open VerificationCapture (wire)
open VerificationDenyTape (history)
open VerificationSelectorState (State enc Inv signNext verifyNext B C D)
open VerificationSigningPacket (dest next reply)
open SigChallengeIDJournalFrame (outer)
open VerificationSelectorExit (value)
open Foundations.VerificationSelectorFamily

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : MAC.Params) (L N R : ℕ)
    (A : Machine 4) (x : W) (u : σ) (limit : ∀ q v,∀ z∈(O (0,q) v).support,z.1.length≤L) :
    (machine p L N R A).runWith O x u =
      (A.runWith (host O p R) x ((.live N,[]),u)).map fun z => (z.1,z.2.2) := by
  exact Foundations.VerificationSelectorFamily.realized O p L N R A x u limit
