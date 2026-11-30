import Definitions.Def_Foundations_SigmaReplayClosedQueue

open SigabaNeo Foundations Foundations.SigmaReplayClosedQueue

theorem solution :
    ∃ C d : ℕ, ∀ p : Params, (machine p).cost ≤ C*(size p+1)^d ∧
      (0<p.slots → (∀ x z,z∈(p.base.R.run x).support → z.length=p.width+1) →
      ∀ s, SigmaReplayQueue.Fits p.slots p.base.j p.width s →
        (machine p).run (SigmaReplayLoop.framed s)=
        (SigmaReplayLoop.iterate (SigmaReplayLoop.step p.base.j p.width (kernel p)) p.clock s).map SigmaReplayQueue.pack) := by
  obtain ⟨C,d,h⟩ := uniform
  exact ⟨C,d,fun p => ⟨h p,execution p⟩⟩
