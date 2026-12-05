import Definitions.Def_Foundations_IDRequestRoute

open SigabaNeo Cslib Turing.MultiTapeTM Foundations Foundations.IDRequestRoute Foundations.IDNormalSlot Foundations.IDHostCircuit

/-- A uniform four-channel request dispatcher for public marked-slot and normalized verifier traffic. -/
theorem Foundations.IDRequestRoute.channel_requests {h : ℕ} (i : Arg) (marked : Bool) (ch : Fin 4) (q : W) (b : Bool) (tag : W)
    (ss : Fin i.r → Slot h) (tagOk : ∃ j : Fin i.r, tag=unary j)
    (cap : (packet q b tag ss).length ≤ i.N) :
    ((route marked ch).gate i).M.run (packet q b tag ss)=PMF.pure (optionWord (target marked ch q b tag ss)) := by
  sorry
