import Definitions.Def_Foundations_OneAssociatedSigningInline

open Foundations
open SigabaNeo Cslib Turing OneAssociatedGame EtMR
open OneAssociatedSemantic (parse deny)
open Foundations.OneAssociatedSigningInline

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (A : Machine 2) (p : Params) (E : Impl Cipher.sig)
    (ke : W) (b : Bool) (lim : ℕ) (hlim : ∀ x u z,z∈(O (0,x) u).support → z.1.length≤lim) (w : W) (u : σ) :
    (machine A p E ke b lim).runWith O w u =
      (A.runWith (host p E ke b O) w ([],u)).map (fun r => (r.1,r.2.2)) := by
  exact OneAssociatedSigningInline.faithful O A p E ke b lim hlim w u
