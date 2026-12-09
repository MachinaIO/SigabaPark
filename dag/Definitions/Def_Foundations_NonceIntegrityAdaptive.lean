import Definitions.Def_Foundations_NonceIntegrityTransition

namespace Foundations.NonceIntegrityAdaptive
open SigabaNeo CSM NonceSealTape NonceRouteWorkspace NonceIntegrityHandler NonceIntegrityTransition

def answerCap (R tag : ℕ) := 2*(R+tag)+2

noncomputable def machine (p : AEAD.Params) (R : ℕ) (M : NonceCipher.Params)
    (J : Impl NonceCipher.sig) (ke : List Bool) (A : Machine 1) : Machine 1 :=
  let H := handler p A.time R M J ke
  InlineFwd.fwdMachine (fun _ : Fin 1 => H) A [] H.time (answerCap R (J.machine NonceCipher.Alg.enc).time)

def inv (p : AEAD.Params) (T : ℕ) (used : List (List Bool)) :=
  used.length ≤ T ∧ ∀ w ∈ used,w.length=p.nonceLen

theorem keeps {σ : Type} (p : AEAD.Params) (T R : ℕ) (M : NonceCipher.Params)
    (J : Impl NonceCipher.sig) (ke : List Bool) (O : Fin 1 × W → StateT σ PMF W)
    (hR : ∀ w u, ∀ z ∈ (O (0,w) u).support,z.1.length ≤ R)
    (o : Fin 1) (q : W) (used : List W) (u : σ) (hs : inv p T used)
    (z : W × List W × σ) (hz : z ∈ (joint p T M J ke O (o,q) (used,u)).support) :
    inv p T z.2.1 ∧ z.1.length ≤ answerCap R (J.machine NonceCipher.Alg.enc).time := by
  simp only [joint] at hz
  split at hz
  · obtain rfl : z=([],used,u) := by simpa using hz
    exact ⟨hs,Nat.zero_le _⟩
  · rename_i m d iv e
    obtain ⟨_,room,hlen⟩ := NonceIntegrityPlan.fields _ _ _ _ _ _ _ e
    obtain ⟨c,hc,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    have h₁ := hR _ _ _ hw
    have h₂ := ElGamalR.length_out1_le J NonceCipher.Alg.enc _ _ c hc
    exact ⟨⟨by simp; omega,by simpa using And.intro hlen hs.2⟩,by simp [GGM.length_encodeTuple',answerCap]; omega⟩

theorem run {σ : Type} (p : AEAD.Params) (R : ℕ) (M : NonceCipher.Params) (J : Impl NonceCipher.sig)
    (ke : W) (A : Machine 1) (O : Fin 1 × W → StateT σ PMF W)
    (hR : ∀ w u, ∀ z ∈ (O (0,w) u).support,z.1.length ≤ R)
    (empty : ∀ u, O (0,[]) u = PMF.pure ([],u)) (x : W) (u : σ) :
    (machine p R M J ke A).runWith O x u =
      (A.runWith (joint p A.time M J ke O) x ([],u)).map (fun z => (z.1,z.2.2)) := by
  apply InlineFwd.runWith_fwdMachine _ A [] _ _ O encodeTuple (inv p A.time) _
  · intro _; rfl
  · intro o q used hq hs
    obtain rfl : o=0 := Subsingleton.elim .. 
    exact handler_law p A.time R M J ke O hR empty q used hq hs.1 hs.2
  · intro o q used u _ hs z hz
    exact keeps _ _ _ _ _ _ O hR o q used u hs z hz
  · exact ⟨by simp,by simp⟩
  · rfl

noncomputable def workload (p : AEAD.Params) (T R : ℕ) (M : NonceCipher.Params)
    (J : Impl NonceCipher.sig) (ke : W) :=
  let n := scale p T R M J ke
  4*(nn (carrier 0)+4096*n)+4 + NonceIntegrityRequest.budget p T M J ke +
    glueBudget n + answerCap R (J.machine NonceCipher.Alg.enc).time

theorem cost (p : AEAD.Params) (R : ℕ) (M : NonceCipher.Params)
    (J : Impl NonceCipher.sig) (ke : W) (A : Machine 1) :
    (machine p R M J ke A).cost ≤ RedJointCost.factorFor 1 1 * (workload p A.time R M J ke)^20 * A.cost := by
  let T := A.time
  let n := scale p T R M J ke
  let C := carrier n
  let P := NonceIntegrityRequest.machine p T M J ke
  let S := NonceRouteReply.machine n
  let H := handler p T R M J ke
  let Y := workload p T R M J ke
  let B := 4*nn C+4+P.cost+S.cost
  have hp : P.cost ≤ NonceIntegrityRequest.budget p T M J ke := NonceIntegrityRequest.cost ..
  have hs : S.cost ≤ glueBudget n := NonceRouteReply.cost n
  have he : nn C=nn (carrier 0)+4096*n := width_eq n
  have hB : B ≤ Y := by dsimp [B,Y,workload]; rw [he]; dsimp [n] at hs; omega
  have hT : T ≤ n := by dsimp [n,scale,NonceIntegrityRequest.scale,NonceRoutePrivacy.span]; omega
  have hl : answerCap R (J.machine NonceCipher.Alg.enc).time ≤ Y := by dsimp [Y,workload]; omega
  have h₁ : 1 ≤ Y := by dsimp [B] at hB; omega
  have hx : H.time ≤ 1000000*Y^2 ∧ Fintype.card H.State ≤ 1000000*Y^2 :=
    RedJointCost.exchange C (ops:=1) 0 (padded P S) P S (pad_left ..) (pad_right ..) T R B Y false
      h₁ (by dsimp [B] at hB; omega) (by dsimp [B] at hB; omega) hB
      (by dsimp [B] at hB; omega) (by dsimp [B] at hB; omega)
  have hk : 3^max P.tapes S.tapes ≤ Y := by
    rcases le_total P.tapes S.tapes with h|h
    · rw [max_eq_right h]; have := EtMR.pow_tapes_le S; dsimp [B] at hB; omega
    · rw [max_eq_left h]; have := EtMR.pow_tapes_le P; dsimp [B] at hB; omega
  apply (InlineFwd.cost_fwdMachine_le ..).trans
  exact Nat.mul_le_mul_right _ (RedJointCost.factorFor_le (fun _ : Fin 1 => H) _ _ Y h₁ hk (fun _ => hx.2) hx.1 hl)

end Foundations.NonceIntegrityAdaptive
