import Definitions.Def_Foundations_OneAssociatedPrivacyInline

open Foundations
open SigabaNeo Cslib Turing Tape Tape.Prog HashSignS EtMR CSM NonceRouteWorkspace OneAssociatedGame
open OneAssociatedSemantic (parse deny)
open OneAssociatedPrivacyExchange (span scale)
open Foundations.OneAssociatedPrivacyInline

theorem solution {σ : Type} (p : Params) (I : Impl MAC.sig) (k : W) (A : Machine 2) (R : ℕ) (O : Fin 1 × W → StateT σ PMF W)
    (bound : ∀ x u z,z∈(O (0,x) u).support → z.1.length≤R) (neutral : ∀ u,O (0,[]) u=PMF.pure ([],u)) (w : W) (u : σ) :
    (machine p I k A R).runWith O w u=(A.runWith (host p I k O) w ([],u)).map (fun r => (r.1,r.2.2)) := by
  exact OneAssociatedPrivacyInline.faithful p I k A R O bound neutral w u
