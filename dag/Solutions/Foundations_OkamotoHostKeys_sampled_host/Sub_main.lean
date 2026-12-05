import Definitions.Def_Foundations_OkamotoHostKeys

namespace Foundations.OkamotoHostKeys
open SigabaNeo Cslib DLog ShamirRoot OkamotoClockedInverter OkamotoPublicRouting
open OkamotoPrivateHost (Config Word enc)

theorem _root_.solution {S : Type} (i : Config) (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (h : ZMod P.q) (t : ℕ)
    (init : ZMod P.q × ZMod P.q → S) (pk sk : S → Word) (Good : S → Prop)
    (pack : ∀ ab,pk (init ab)=key P v h ab ∧ sk (init ab)=hidden P v h ab)
    (start : ∀ ab∈(Okamoto.drawPair P.q t).support,Good (init ab))
    (O : Fin 5 × Word → StateT S PMF Word)
    (cap : ∀ s,Good s → (enc pk sk s).length ≤ i.S) (readable : ∀ s,Good s → (pk s).length ≤ i.U)
    (localCall : ∀ j q s,q.length≤(OkamotoPrivateHost.fetcher i).time → Good s →
      (i.ports j).run (encodeTuple [q,enc pk sk s])=(O (j,q) s).map (fun z => encodeTuple [z.1,enc pk sk z.2]))
    (inv : ∀ j q s,q.length≤(OkamotoPrivateHost.fetcher i).time → Good s → ∀ z∈(O (j,q) s).support,
      Good z.2 ∧ z.1.length ≤ i.L) :
    (machine P t i).run (P.elt h.val)=(Okamoto.drawPair P.q t).bind fun ab =>
      (i.A.runWith O (key P v h ab) (init ab)).map fun z => Inline.pairOut z.1 (enc pk sk z.2) := by
  apply Foundations.OkamotoHostKeys.run <;> assumption

end Foundations.OkamotoHostKeys
