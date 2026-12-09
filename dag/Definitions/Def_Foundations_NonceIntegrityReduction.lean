import Definitions.Def_Foundations_NonceIntegrityHost
import Definitions.Def_Foundations_NonceTerminalCost

namespace Foundations.NonceIntegrityReduction
open SigabaNeo Cslib NonceSealTape NonceSealImpl

noncomputable def base (p : AEAD.Params) (R : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (ke : W) (A : Machine 1) := (NonceIntegrityAdaptive.machine p R E I ke A).fixInput (AEAD.paramsWord p)
noncomputable def upper (p : AEAD.Params) (R : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (A : Machine 1) :=
  fixFactor (AEAD.paramsWord p).length * CSM.RedJointCost.factorFor 1 1 *
    (NonceIntegrityAdaptive.workload p A.time R E I (List.replicate E.keyLen false))^20*A.cost

theorem base_cost (p : AEAD.Params) (R : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (ke : W) (A : Machine 1) (hk : ke.length=E.keyLen) : (base p R E I ke A).cost ≤ upper p R E I A := by
  have hh : NonceIntegrityAdaptive.workload p A.time R E I ke =
      NonceIntegrityAdaptive.workload p A.time R E I (List.replicate E.keyLen false) := by
    simp [NonceIntegrityAdaptive.workload,NonceIntegrityHandler.scale,NonceIntegrityRequest.budget,NonceIntegrityRequest.scale,hk]
  apply (Machine.cost_fixInput_le ..).trans
  have h := NonceIntegrityAdaptive.cost p R E I ke A
  rw [hh] at h
  exact (Nat.mul_le_mul_left _ h).trans_eq (by unfold upper; ring)

noncomputable def cap (p : AEAD.Params) (R : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (A : Machine 1) :=
  upper p R E I A + AssociatedEtMForge.budget A.time + 3
noncomputable def adversary (p : AEAD.Params) (R : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (ke : W) (A : Machine 1) := NonceTerminalMachine.machine (base p R E I ke A) (cap p R E I A) R (AssociatedEtMForge.machine A.time)

private theorem clock_le {o : ℕ} (A : Machine o) : A.time ≤ A.cost := Nat.le_add_right ..

theorem fixed (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ) (ke km : W) (A : Machine 1)
    (hk : ke.length = E.keyLen) :
    let p := params s E M ad
    let B := adversary p (J.machine NonceMAC.Alg.sign).time E I ke A
    (B.runWith (NonceMAC.signOracle M J km) (NonceMAC.paramsWord M) []).bind
        (fun z => NonceMAC.forgeryWins M J km z.2 z.1) =
      NonceSealReduction.routed s E I M J ad ke km A := by
  let p := params s E M ad
  let R := (J.machine NonceMAC.Alg.sign).time
  let H := base p R E I ke A
  let F := AssociatedEtMForge.machine A.time
  have hc : H.time≤upper p R E I A := (clock_le H).trans (base_cost p R E I ke A hk)
  have hf : F.time≤AssociatedEtMForge.budget A.time := F.time_le_cost.trans (AssociatedEtMForge.cost _)
  have hD : (NonceTerminalRoutines.core H F).time≤cap p R E I A := by
    change H.time+1+(F.time+2)≤upper p R E I A+AssociatedEtMForge.budget A.time+3; omega
  dsimp only
  rw [adversary,NonceTerminalMachine.run _ _ _ _ hD _ (NonceIntegrityHost.sign_length M J km)]
  dsimp only [H,base]
  rw [Machine.runWith_fixInput,NonceIntegrityHost.run _ _ _ _ _ _ _ (NonceIntegrityHost.sign_length M J km)
      (NonceIntegrityHost.sign_empty M J km),NonceSealReduction.routed,PMF.bind_map,PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext z
  simp only [Function.comp_apply,PMF.bind_map]
  rfl

noncomputable def costBound (p : AEAD.Params) (R : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig) (A : Machine 1) :=
  let U := upper p R E I A
  CSM.RedJointCost.factorFor 2 1*(NonceTerminalCost.budget (cap p R E I A) R (AssociatedEtMForge.machine A.time))^20 *
    ((AssociatedEtMForge.budget A.time+29)*(2*(U+2)^2)*U)

theorem cost (p : AEAD.Params) (R : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (ke : W) (A : Machine 1) (hk : ke.length = E.keyLen) :
    (adversary p R E I ke A).cost ≤ costBound p R E I A := by
  have h := base_cost p R E I ke A hk
  have hh := (clock_le (base p R E I ke A)).trans h
  have hf := (AssociatedEtMForge.machine A.time).time_le_cost.trans (AssociatedEtMForge.cost A.time)
  apply (NonceTerminalCost.cost (base p R E I ke A) (cap p R E I A) R (AssociatedEtMForge.machine A.time)).trans
  unfold costBound
  dsimp only
  gcongr

theorem averaged (s : ℕ) (E : NonceCipher.Params) (I : Impl NonceCipher.sig)
    (M : NonceMAC.Params) (J : Impl NonceMAC.sig) (ad : Finset ℕ) (A : Machine 1)
    (hn : E.nonceLen=M.nonceLen) (dom : NonceSealCorrect.AuthDomain E I M ad) :
    let p := params s E M ad
    prob (AEAD.ciExp p (impl p E I M J) A) (·=true) ≤
      prob ((uniformWord E.keyLen).bind fun ke => NonceMAC.forgeExp M J
        (adversary p (J.machine NonceMAC.Alg.sign).time E I ke A)) (·=true) := by
  apply (NonceSealReduction.averaged s E I M J ad hn dom A).trans_eq
  apply congrArg (fun μ => prob μ (·=true))
  rw [PMF.bind_comm]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro ke hk
  unfold NonceMAC.forgeExp
  apply congrArg (PMF.bind (uniformWord M.keyLen))
  funext km
  exact (fixed _ _ _ _ _ _ _ _ _ (BitString.length_of_mem_support_uniformList hk)).symm

end Foundations.NonceIntegrityReduction
