import Definitions.Def_Foundations_IDPrivateDelivery
/-! # Reachability of both banks during honest delivery
Each external call preserves the one-attempt challenger invariant, and each
local call preserves the bounds on all saved private verifier words. -/
namespace Foundations.IDPrivateHostInv
open SigabaNeo Cslib IDHostCircuit IDPrivateAnswers IDPrivateDelivery
open IDRepeatedHost (State Store publicHost readSlot ordinary)
theorem answer_inv {r : ℕ} (j : Fin r) (p : ID.Params) (I : Impl ID.sig) (vk : W)
    (ch : Fin 4) (q w : W) (s : State r) (hs : IDPrivateHostSpace.Inv I j s)
    (a : W × State r) (ha : a∈(answer j p I vk ch q w s).support) : IDPrivateHostSpace.Inv I j a.2 := by
  unfold answer at ha
  split at ha
  · rw [PMF.mem_support_pure_iff] at ha;subst a;exact hs
  split at ha
  · rw [PMF.mem_support_pure_iff] at ha;subst a;exact IDPrivateHostSpace.started I j s hs
  split at ha
  · split at ha
    · rw [PMF.mem_support_pure_iff] at ha;subst a;exact hs
    next k m _ =>
      split at ha
      · rw [PMF.mem_support_pure_iff] at ha;subst a;exact hs
      next ne =>
        obtain ⟨b,hb,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
        apply (IDPrivateHostSpace.changed p I vk m (decide (ch=2)) j k ne s hs b _).1
        simpa using hb
  · rw [PMF.mem_support_pure_iff] at ha;subst a;exact hs
def Valid {r : ℕ} (I : Impl ID.sig) (j : Fin r) (v : Bool × Store r × ID.GameState) :=
  IDPrivateHostSpace.Inv I j (localState v) ∧ IDHonestReply.Inv v.2.2
theorem next (i : IDPrivateRouter.Job) (p : ID.Params) (I : Impl ID.sig) (vk sk : W)
    (ch : Fin 4) (q : W) (v : Bool × Store i.r × ID.GameState) (hs : Valid I i.mark v)
    (a : W × Bool × Store i.r × ID.GameState)
    (ha : a∈(publicHost (ordinary p I vk sk) i.mark p I vk (ch,q) v).support) : Valid I i.mark a.2 := by
  change a∈(publicHost _ i.mark p I vk (ch,q) (combine (localState v) v.2.2)).support at ha
  rw [←equals i p I vk q ch (localState v) v.2.2 (ordinary p I vk sk)] at ha
  unfold deliver at ha
  split at ha
  · obtain ⟨b,hb,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    exact ⟨answer_inv i.mark p I vk ch q [] _ hs.1 b hb,hs.2⟩
  · obtain ⟨t,ht,ht'⟩ := (PMF.mem_support_bind_iff ..).mp ha
    obtain ⟨b,hb,rfl⟩ := (PMF.mem_support_map_iff ..).mp ht'
    exact ⟨answer_inv i.mark p I vk ch q t.1 _ hs.1 b hb,(IDHonestReply.step p I vk sk _ _ hs.2 t ht).1⟩
end Foundations.IDPrivateHostInv
