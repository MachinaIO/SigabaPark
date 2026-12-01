import Definitions.Def_Foundations_IDPrivateBoot

open Foundations
open SigabaNeo Cslib IDHostCircuit IDPrivateRouter MerkleBounds
open Foundations.IDPrivateBoot

/-- The marked client reads its public key from the challenger's input. Every local verifier starts with an unused slot and impersonation initially disabled. -/
theorem solution (i : Job) (p : ID.Params) (I : Impl ID.sig) (lim : ℕ) (A : Machine 4) (vk : W)
    (hx : (IDRelayGame.input p vk).length ≤ i.N) {τ : Type} (O : Fin 4 × W → StateT τ PMF W) (t : τ) :
    (machine i I lim A).runWith O (IDRelayGame.input p vk) t =
      (A.runWith (IDRawWrapper.joint (code i I lim) O) (IDRelayGame.input p vk)
        (state vk false (empty i.r),t)).map (fun a => (a.1,a.2.2)) := by
  exact Foundations.IDPrivateBoot.run i p I lim A vk hx O t
