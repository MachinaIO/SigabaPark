import Definitions.Def_Foundations_OkamotoPrivateHost

namespace Foundations.OkamotoPrivateHost
open SigabaNeo Cslib ShamirRoot

theorem _root_.solution {S : Type} (i : Config) (O : Fin 5 × Word → StateT S PMF Word) (key priv : S → Word) (Good : S → Prop)
    (cap : ∀ s,Good s → (enc key priv s).length ≤ i.S) (readable : ∀ s,Good s → (key s).length ≤ i.U)
    (localCall : ∀ j q s,q.length≤(fetcher i).time → Good s →
      (i.ports j).run (encodeTuple [q,enc key priv s])=(O (j,q) s).map (fun z => encodeTuple [z.1,enc key priv z.2]))
    (inv : ∀ j q s,q.length≤(fetcher i).time → Good s → ∀ z∈(O (j,q) s).support,Good z.2 ∧ z.1.length ≤ i.L)
    (s : S) (hs : Good s) :
    (machine i).run (enc key priv s)=
      (i.A.runWith O (key s) s).map (fun z => Inline.pairOut z.1 (enc key priv z.2)) := by
  apply Foundations.OkamotoPrivateHost.run <;> assumption

end Foundations.OkamotoPrivateHost
