import Definitions.Def_Foundations_OkamotoAdaptiveFork

/-! Replacing the fork's ideal two-coordinate secret with the output of the
external-base native key generator. The decoder observes a key packet only
inside the security experiment. -/
set_option maxHeartbeats 1500000
namespace Foundations.OkamotoSampledFork
open SigabaNeo Cslib Cslib.Probability DLog OkamotoActive OkamotoAdaptiveFork SigmaImpersonation
open scoped ENNReal Cslib.Probability.PMF
variable (P : ZpParams) [Fact P.q.Prime] (v : P.Valid)
variable {C : Type} [Fintype C] [Nonempty C] [DecidableEq C] (ι : C ↪ K P)
variable (A : Attack C (K P) (List Bool) P.q)
noncomputable def packet (h : K P) (a : K P × K P) :=
  encodeTuple [(Okamoto.model P v h).vword ((Okamoto.model P v h).linear 0 a),(Okamoto.model P v h).xword a]
theorem inj (h : K P) : Function.Injective (packet P v h) := by
  intro a b e
  have := encodeTuple_injective e
  exact (Okamoto.model P v h).xword.injective (List.cons.inj (List.cons.inj this).2).1
noncomputable def body (p : SigmaProtocol.Params) (J : K P → Impl SigmaProtocol.sig) (B : Machine 2)
    (h : K P) (k : K P × K P) :=
  (recovered ι (1:K P) A (start 1 (OkamotoProbeGame.probe P v p J B) h k.1 k.2)).bind fun o =>
    (OkamotoProbeGame.after P v k.1 k.2 o).map fun raw => decide (raw=encodeTuple [OkamotoCollisionTape.sc P h])
noncomputable def game (p : SigmaProtocol.Params) (J : K P → Impl SigmaProtocol.sig) (B : Machine 2) (t : ℕ) :=
  (Probability.PMF.uniformOfFintype (K P)).bind fun h =>
    ((OkamotoClosedKey.keygen P t).run (P.elt h.val)).bind fun w =>
      body P v ι A p J B h (Function.invFun (packet P v h) w)
theorem close (p : SigmaProtocol.Params) (J : K P → Impl SigmaProtocol.sig) (B : Machine 2) (t : ℕ) :
    CloseTo (game P v ι A p J B t) (OkamotoProbeGame.game P v ι A p J B)
      (ENNReal.ofReal (loss t 1 P.q)) := by
  let U := Probability.PMF.uniformOfFintype (K P)
  let f := body P v ι A p J B
  let test := fun h w => f h (Function.invFun (packet P v h) w)
  change CloseTo (U.bind fun h => ((OkamotoClosedKey.keygen P t).run (P.elt h.val)).bind (test h))
    (U.bind fun h => U.bind fun b => U.bind fun a => f h (a,b)) _
  apply CloseTo.bind_right
  intro h _
  have paired (a b : K P) : test h (packet P v h (a,b))=f h (a,b) := by
    dsimp only [test]
    rw [Function.leftInverse_invFun (inj P v h)]
  have e := OkamotoClosedKey.loss P t v h (test h)
  change dist _ (U.bind fun a => U.bind fun b => test h (packet P v h (a,b))) ≤ _ at e
  simp only [paired] at e
  rw [PMF.bind_comm U U (fun a b => f h (a,b))] at e
  exact Probability.closeTo_of_dist_le_ofReal (by simpa only [loss,Nat.cast_one,one_mul] using e)

theorem security (p : SigmaProtocol.Params) (J : K P → Impl SigmaProtocol.sig) (B : Machine 2) (t k : ℕ)
    (laws : ∀ h,Okamoto.ProtocolLaws P v h p t (J h)) :
    let ε := (attempt P ι A (OkamotoProbeGame.probe P v p J B) true).toReal
    let δ := loss t B.time P.q
    (ε^2-ε/Fintype.card C-2*δ)*(1-1/(P.q:ℝ))≤(game P v ι A p J B k true).toReal+δ+loss k 1 P.q := by
  have first := OkamotoAdaptiveFork.security P v ι A p J B t laws
  have second := abs_le.mp (event (show 0≤loss k 1 P.q by unfold loss; positivity) (close P v ι A p J B k))
  dsimp only at *
  linarith
end Foundations.OkamotoSampledFork
