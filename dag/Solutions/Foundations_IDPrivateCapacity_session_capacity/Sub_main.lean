import Definitions.Def_Foundations_IDPrivateCapacity

open Foundations
open SigabaNeo Cslib IDHostCircuit IDPrivateProjection IDPrivateRouter IDPrivatePort
open Foundations.IDPrivateCapacity

/-- Each live row is charged at the first verifier's clock. The whole request and the continuation packet fit even when all sessions are pending simultaneously. -/
theorem solution (p : ID.Params) (I : Impl ID.sig) (A : Machine 4) {r : ℕ} (j : Fin r) (vk q w : W)
    (phase : Bool) (s : IDRepeatedHost.Store r) (key : vk.length≤(I.machine ID.Alg.gen).time)
    (hs : ∀ j,bounded (I.machine ID.Alg.verify1).time (s j)) (hq : q.length≤A.time) (hw : w.length≤IDHonestReply.limit I) :
    (IDRelayGame.input p vk).length ≤ (job p I A j).N ∧
    (encodeTuple [q,state vk phase (encode s)]).length ≤ (job p I A j).N ∧
    (packed vk q w phase (encode s)).length ≤ (job p I A j).N := by
  exact Foundations.IDPrivateCapacity.fits p I A j vk q w phase s key hs hq hw
