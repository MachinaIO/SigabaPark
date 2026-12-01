import Definitions.Def_Foundations_AKEClockDomains
import Definitions.Def_Foundations_SigChallengeIDLaws

/-! # Admissible AKE1 CA queries under unrestricted registration
At attacker clock T, the CA signature instance is required to cover every
message length up to certBound g T. Honest registration uses generated public
keys; corrupt registration uses arbitrary wire keys. Both issue exactly the
original certificate, including on adversarially chosen key pairs.
-/
namespace Foundations.AKERegistrationDomains
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKEClockDomains

theorem decoded {n : ℕ} {q : W} {args : List W} (h : decodeArgs n q=some args) :
    encodeTuple args=q := by
  unfold decodeArgs at h
  split at h
  next hp => cases h;exact (Classical.choose_spec hp).2
  next => contradiction

theorem field {n : ℕ} {q w : W} {args : List W} (h : decodeArgs n q=some args) (hw : w∈args) :
    w.length≤q.length := decoded h ▸ SchnorrID.length_le_encodeTuple_of_mem hw

theorem honest (g : Config) (T : ℕ) (cover : Covers g.a.msgLens (certBound g T))
    (id : W) (bound : id.length≤T) (ek vk : W × W)
    (he : ek∈(PKE.keyGen g.e g.E).support) (hv : vk∈(Signature.keyGen g.s g.S).support) :
    Signature.IsMsg g.a (payload ⟨id,ek.1,vk.1⟩) := by
  have pk : ek.1.length≤(g.E.machine PKE.Alg.keyGen).time := by
    unfold PKE.keyGen out2 Impl.run at he
    rw [PMF.map_comp,PMF.mem_support_map_iff] at he
    obtain ⟨w,hw,rfl⟩ := he
    exact (SchnorrID.length_getD_decodeTuple_le ..).trans (MLoop.length_le_time_of_mem_run _ _ _ hw)
  have sk := (SigChallengeID.sig_sizes g.s g.S vk hv).1
  exact AKEMessageDomains.bounded_certificate _ _ _ _ _ bound (pk.trans (Nat.le_max_right ..))
    (sk.trans (Nat.le_max_right ..)) cover

theorem corrupt (g : Config) (T : ℕ) (cover : Covers g.a.msgLens (certBound g T))
    (q id ek vk : W) (bounded : q.length≤T) (read : decodeArgs 3 q=some [id,ek,vk]) :
    Signature.IsMsg g.a (payload ⟨id,ek,vk⟩) := by
  have h (w : W) (hw : w∈[id,ek,vk]) := (field read hw).trans bounded
  exact AKEMessageDomains.bounded_certificate _ _ _ _ _ (h _ (by simp))
    ((h _ (by simp)).trans (Nat.le_max_left ..)) ((h _ (by simp)).trans (Nat.le_max_left ..)) cover

noncomputable def guardedIssue (g : Config) (sk : W) (u : Public) :=
  if Signature.IsMsg g.a (payload u) then issue g sk u else PMF.pure (⟨u,[]⟩ : Cert)

noncomputable def registration (g : Config) (id : W) (s : State) : PMF (Event × State) :=
  if id∈ids s ∨ id∈s.corrupt then rejected s else
  (PKE.keyGen g.e g.E).bind fun ek => (Signature.keyGen g.s g.S).bind fun vk =>
    (guardedIssue g s.authority.2 ⟨id,ek.1,vk.1⟩).map (fun c =>
      (event [],{s with users:=⟨c,ek.2,vk.2⟩::s.users}))

noncomputable def corruptRegistration (g : Config) (q : W) (s : State) : PMF (Event × State) :=
  match decodeArgs 3 q with
  | some [id,e,v] => if id∈ids s then rejected s else
      (guardedIssue g s.authority.2 ⟨id,e,v⟩).map (fun c =>
        (event (certWord c),trace {s with corrupt:=id::s.corrupt} (encodeTuple [unary 0,id])))
  | _ => rejected s

theorem register_eq (g : Config) (A : Machine 7) (cover : Covers g.a.msgLens (certBound g A.time))
    (q : W) (s : State) (hw : q.length≤A.time) :
    register g q s=registration g q s ∧ malicious g q s=corruptRegistration g q s := by
  constructor
  · unfold register registration
    split
    · rfl
    · apply Probability.PMF.bind_congr_on_support
      intro ek he
      apply Probability.PMF.bind_congr_on_support
      intro vk hv
      simp [guardedIssue,honest g A.time cover q hw ek vk he hv]
  · unfold malicious corruptRegistration
    by_cases good : ∃ id ek vk, decodeArgs 3 q=some [id,ek,vk]
    · obtain ⟨id,ek,vk,h⟩ := good
      rw [h]
      simp [guardedIssue,corrupt g A.time cover q id ek vk hw h]
    · split
      next id ek vk eq => exact False.elim (good ⟨id,ek,vk,eq⟩)
      next =>
        split
        next id ek vk eq => exact False.elim (good ⟨id,ek,vk,eq⟩)
        next => rfl

end Foundations.AKERegistrationDomains
