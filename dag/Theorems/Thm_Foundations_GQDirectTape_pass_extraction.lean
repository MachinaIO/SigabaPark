import Definitions.Def_Foundations_GQDirectTape

open SigabaNeo Cslib Foundations
open SigabaNeo.Lattices.Algo Foundations.GQTape Foundations.GQDirectTape

/-- Two accepting responses to distinct challenges of the same commitment produce an RSA root from the exact pass outputs and the retained public key. -/
theorem Foundations.GQDirectTape.pass_extraction (w h n e : ℕ) [NeZero n] (y t z z' : U n) (c d : Fin e)
    (hn : 1<n) (hw : n<2^w) (hh : 0<h) (hp : e.Prime) (hc : c.val<2^h) (hd : d.val<2^h)
    (ne : c≠d) (acc : z^e=t*y^c.val) (acc' : z'^e=t*y^d.val) :
    let l := pass (toBits h c.val) (word w z)
    let r := pass (toBits h d.val) (word w z')
    ∃ u : U n,u^e=y ∧ (finish w h n e).M.run (encodeTuple [passes l r,word w y])=PMF.pure (word w u) := by
  sorry
