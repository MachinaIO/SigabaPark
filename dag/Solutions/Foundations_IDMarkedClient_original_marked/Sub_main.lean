import Definitions.Def_Foundations_IDMarkedClient

open SigabaNeo Cslib Foundations Foundations.IDMarkedClient Foundations.IDHostCircuit Foundations.IDMarkedFamily

/-- The live machine restores the adversary after every request. Its external state and output have the same joint law as the public marked-slot game. -/
theorem solution {τ : Type} (i : Setting) (A : Machine 4) (time : A.time≤ i.k.T) (vk : W)
    (key : vk.length≤ i.k.keySize) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws i.k.p i.k.I i.k.h vk keep g) (O : Fin 4 × W → StateT τ PMF W)
    (cap : ∀ a b v,v∈(O a b).support → v.1.length≤ i.lim) (x : W) (t : τ) :
    (machine i A vk).runWith O x t=
      (A.runWith (IDRepeatedHost.publicHost O i.j i.k.p i.k.I vk) x
        (IDMarkedCoupling.project keep i.j (IDSessionResume.initial i.k.r i.k.h [],t))).map (fun a => (a.1,a.2.2.2)) := by
  exact IDMarkedClient.run i A time vk key keep g law O cap x t
