import Definitions.Def_Foundations_GQProverGame

open SigabaNeo SigabaNeo.Lattices.Algo Cslib Foundations Foundations.SigmaORView Foundations.SigmaProverFork Foundations.GQProverGame

/-- The actual compiled inverter succeeds on a uniform RSA unit with probability at least the square of the honest-key impersonation probability minus the fair challenge loss. -/
theorem solution (w v h n e : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^w) (he : e<2^w)
    (hp : e.Prime) (cop : (Nat.card (ZMod n)ˣ).Coprime e)
    (A M : Machine) (μ : (ZMod n)ˣ → PMF (W × W))
    (first : ∀ k : (ZMod n)ˣ, A.run (toBits w (k:ZMod n).val)=(μ k).map report)
    (st : ∀ k i, i∈(μ k).support → i.1.length=w ∧ i.2.length=v)
    (resp : ∀ k i, i∈(μ k).support → ∀ c : W,c.length=h →
      ∀ z∈(M.run (encodeTuple [encodeTuple [toBits w (k:ZMod n).val,i.1],i.2,c])).support,z.length=w) :
    let keys := Probability.PMF.uniformOfFintype (ZMod n)ˣ
    let ε := (keys.bind (fun s => honest w h n e μ M (s^e)) true).toReal
    ε^2-ε/2^h ≤ (keys.bind (solve w v h n e A M) true).toReal := by
  exact Foundations.GQProverGame.uniform_game w v h n e hn hw he hp cop A M μ first st resp
