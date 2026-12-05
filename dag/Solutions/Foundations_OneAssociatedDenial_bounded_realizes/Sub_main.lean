import Definitions.Def_Foundations_OneAssociatedDenial

open SigabaNeo Cslib Turing Foundations
open Foundations.OneAssociatedGame (Params)
open Foundations.OneAssociatedDenial

theorem solution {σ : Type} (O : Fin 1 × Word → StateT σ PMF Word) (p : Params)
    (Q W n B : ℕ) (q : Word) (cs : List Word) (hq : q.length≤Q) (hn : cs.length≤n)
    (hw : ∀ c∈cs,c.length<W) (hb : q.length≤B) (hl : (encodeTuple cs).length≤B) :
    Relay.FwdRuns O (routine p Q W n B) (Inline.layout (m:=3) q [] (encodeTuple cs))
      (fun u => PMF.pure (Inline.layout q (OneAssociatedSemantic.deny p q cs) (encodeTuple cs),u)) := by
  exact OneAssociatedDenial.realizes O p Q W n B q cs hq hn hw hb hl
