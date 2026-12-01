import Definitions.Def_Foundations_NoncePadJournalDriver

open SigabaNeo Cslib Foundations Foundations.NoncePadJournalJob Foundations.NoncePadJournalRouter
open Foundations.NoncePadJournalDriver

theorem solution {σ : Type} (p : NonceMAC.Params) (H : ℕ) (A : Machine 3) (O G : Fin 1 × W → StateT σ PMF W)
    (same : ∀ b q,q.length≤A.time → (route p b q).needle≠[] →
      O (0,(route p b q).command)=G (0,(route p b q).command))
    (cap : ∀ b q,q.length≤A.time → ∀ u, (route p b q).needle≠[] →
      ∀ z∈(G (0,(route p b q).command) u).support,z.1.length≤H) (x : W) (u : σ) :
    (machine p H A).runWith O x u=(A.runWith (joint p G) x ([[]],u)).map fun z => (z.1,z.2.2) := by
  exact Foundations.NoncePadJournalDriver.run p H A O G same cap x u
