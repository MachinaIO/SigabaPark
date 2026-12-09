import Definitions.Def_Foundations_IDPublicPost

open SigabaNeo Cslib Foundations Foundations.IDPublicPost Foundations.IDHostCircuit

/-- Ordinary queries continue to reach the external oracle, while the terminal request evaluates the supplied tape machine, including on adversary timeout. -/
theorem Foundations.IDPublicPost.terminal_postprocess {τ : Type} (i : Job) (O : Fin 1 × W → StateT τ PMF W)
    (hlen : ∀ q t a,a∈(O q t).support → a.1.length≤ i.h) (x : W) (t : τ) :
    (machine i).runWith O x t=(i.A.runWith O x t).bind fun a => (i.M.run a.1).map fun w => (w,a.2) := by
  sorry
