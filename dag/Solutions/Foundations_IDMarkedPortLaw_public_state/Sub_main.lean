import Definitions.Def_Foundations_IDMarkedPortLaw

open SigabaNeo Cslib Foundations Foundations.IDDispatchCall Foundations.IDOptionalPort Foundations.IDMarkedPortLaw SigabaNeo.Tape

/-- On all four source channels the external state induced by the marked forwarding phase agrees with the public host, including locally answered requests. -/
theorem solution {τ : Type} {r h : ℕ} (D : Machine) (O : Fin 4 × W → StateT τ PMF W) (j : Fin r)
    (p : ID.Params) (I : Impl ID.sig) (vk : W) (ch : Fin 4) (q : W) (active : Bool)
    (ss : IDRepeatedHost.Store r) (slots : Fin r → IDNormalSlot.Slot h) (v : Store 42) (lim : ℕ) (t : τ) :
    ((ProbOracleComp.runWith O (result D ch lim q v (IDRequestRoute.target true ch q active (unary j) slots))) t).map Prod.snd =
      (IDRepeatedHost.publicHost O j p I vk (ch,q) (active,ss,t)).map (fun a => a.2.2.2) := by
  exact IDMarkedPortLaw.public_marginal D O j p I vk ch q active ss slots v lim t
