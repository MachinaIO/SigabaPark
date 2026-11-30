import Definitions.Def_Foundations_HashBidSalt

open Cslib Foundations Foundations.HashBidSalt SigabaNeo

theorem solution (b n : ℕ) (hn : n ≤ b) (H : Machine) : (commit b n H).cost ≤
    LinearSigma.Generic.charge b (GGMHM.KM * (3*n+2)^2) *
      (500000*(TDFExchange.routeK*(b+1)^4)*(Carry.onFirstFactor (TDFExchange.cap b)*H.cost)) ∧
    ∀ m : W, m.length ≤ b → (commit b n H).run m = (uniformWord n).bind fun r =>
      (H.run (encodeTuple [m,r])).map (fun c => encodeTuple [c,r]) := ⟨cost b n H,fun m hm => law b n hn H m hm⟩
