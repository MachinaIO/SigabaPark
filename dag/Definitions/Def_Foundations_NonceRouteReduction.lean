import Definitions.Def_Foundations_NonceRouteHost

namespace Foundations.NonceRouteReduction
open SigabaNeo Cslib NonceSealTape NonceSealImpl

noncomputable def adversary (p : AEAD.Params) (R : ℕ) (M : NonceMAC.Params) (J : Impl NonceMAC.sig)
    (km : W) (A : Machine 1) := (NonceRouteAdaptive.machine p R M J km A).fixInput (AEAD.paramsWord p)

theorem fixed (p : AEAD.Params) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ke km : W) (A : Machine 1) (b : Bool)
    (hm : E.msgLens=p.msgLens) (hn : E.nonceLen=p.nonceLen) :
    let O := NonceCipher.ncpaOracle E I b ke
    (adversary p (I.machine NonceCipher.Alg.enc).time M J km A).runWith O (NonceCipher.paramsWord E) [] =
      A.runWith (AssociatedEtMPrivacy.router p M J km O) (AEAD.paramsWord p) [] := by
  intro O
  let x := AEAD.paramsWord p
  have h := Relay.runWith_stateMap (NonceRouteHost.capped p A.time M J km O)
    (NonceRouteTransition.joint p A.time M J km O) (fun s => (s,s))
    (NonceRouteHost.diagonal p A.time M J km E I b ke hm hn) (A.machine.runOracle A.time x) []
  change A.runWith _ x ([],[]) = (A.runWith _ x []).map _ at h
  rw [adversary,Machine.runWith_fixInput,NonceRouteAdaptive.run _ _ _ _ _ _ O
    (NonceRouteHost.oracleLength E I b ke) (NonceRouteHost.empty E I b ke),h,PMF.map_comp]
  rw [NonceRouteHost.cap_exact p M J km E I b ke A]
  exact PMF.map_id _

theorem averaged (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ) (A : Machine 1) (b : Bool) :
    let p := params s E M ad
    AEAD.cpaExp p (impl p E I M J) b A =
      (uniformWord M.keyLen).bind fun km => NonceCipher.ncpaExp E I b
        (adversary p (I.machine NonceCipher.Alg.enc).time M J km A) := by
  dsimp only
  rw [NonceSealPrivacy.averaged,PMF.bind_comm]
  apply congrArg (PMF.bind (uniformWord M.keyLen))
  funext km
  unfold NonceCipher.ncpaExp
  apply congrArg (PMF.bind (uniformWord E.keyLen))
  funext ke
  exact (fixed _ _ _ _ _ ke km A b rfl rfl).symm

noncomputable def loss (p : AEAD.Params) (T R : ℕ) (M : NonceMAC.Params) (J : Impl NonceMAC.sig) :=
  fixFactor (AEAD.paramsWord p).length * CSM.RedJointCost.factorFor 1 1 *
    (NonceRouteAdaptive.workload p T R M J (List.replicate M.keyLen false))^20

theorem cost (p : AEAD.Params) (R : ℕ) (M : NonceMAC.Params) (J : Impl NonceMAC.sig)
    (km : W) (A : Machine 1) (hk : km.length=M.keyLen) :
    (adversary p R M J km A).cost ≤ loss p A.time R M J*A.cost := by
  have hh : NonceRouteAdaptive.workload p A.time R M J km =
    NonceRouteAdaptive.workload p A.time R M J (List.replicate M.keyLen false) := by
    simp [NonceRouteAdaptive.workload,NonceRouteHandler.scale,hk]
  apply (Machine.cost_fixInput_le ..).trans
  have h := NonceRouteAdaptive.cost p R M J km A
  rw [hh] at h
  exact (Nat.mul_le_mul_left _ h).trans_eq (by unfold loss; ring)

end Foundations.NonceRouteReduction
