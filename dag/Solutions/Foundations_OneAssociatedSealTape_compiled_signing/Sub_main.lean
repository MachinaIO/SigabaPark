import Definitions.Def_Foundations_OneAssociatedSealTape

open Foundations SigabaNeo Foundations.OneAssociatedGame Foundations.OneAssociatedSealTape

theorem solution (B : ℕ) (p : MAC.Params) (I : Impl MAC.sig) (k c d : W)
    (hp : (MAC.paramsWord p).length≤B) (hk : k.length≤B) (hc : c.length≤B) (hd : d.length≤B)
    (ht : (I.machine MAC.Alg.sign).time≤B) :
    (signer B p I k).run (encodeTuple [c,d])=(MAC.sign p I k (encodeTuple [c,d])).map (fun t => reply c t d) ∧
    (signer B p I k).cost ≤ signBudget B (I.machine MAC.Alg.sign).cost := by
  exact ⟨OneAssociatedSealTape.sign_law B p I k c d hp hk hc hd ht,OneAssociatedSealTape.sign_cost B p I k⟩
