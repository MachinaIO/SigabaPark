import Definitions.Def_Foundations_IDWholeRelay

open SigabaNeo Cslib Foundations Foundations.IDWholeRelay Foundations.IDSessionHandler

/-- Each physical handler runs two supplied closed machines and can make one stateful external call. The relay returns control to the original machine after every handler, until its original clock expires. -/
theorem solution {n m : ℕ} {σ τ : Type} (p : Ports n m) (A : Machine n) (L : ℕ)
    (O : Fin m × W → StateT τ PMF W) (enc : σ → W) (inv : σ → Prop)
    (ask : Fin n → W → σ → Option W) (joint : Fin n × W → StateT (σ × τ) PMF W)
    (width : ∀ s,inv s → (enc s).length≤p.stateCap)
    (pre : ∀ o q s,q.length≤A.time → inv s → (p.pre o).run (encodeTuple [q,enc s])=
      PMF.pure (IDRequestRoute.optionWord (ask o q s)))
    (post : ∀ o q s t,q.length≤A.time → inv s →
      serve (p.post o) (p.port o) p.limit q (enc s) (ask o q s) O t=
        (joint (o,q) (s,t)).map fun a => ((a.1,enc a.2.1),a.2.2))
    (bounded : ∀ o q s t,q.length≤A.time → inv s → ∀ a∈(joint (o,q) (s,t)).support, inv a.2.1 ∧ a.1.length≤L)
    (s : σ) (valid : inv s) (x : W) (t : τ) :
    (wrapper p A (enc s) L).runWith O x t=(A.runWith joint x (s,t)).map (fun a => (a.1,a.2.2)) := by
  exact IDWholeRelay.run p A L O enc inv ask joint width pre post bounded s valid x t
