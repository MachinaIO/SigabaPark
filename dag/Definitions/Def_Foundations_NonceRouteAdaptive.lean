import Definitions.Def_Foundations_NonceRouteTransition

namespace Foundations.NonceRouteAdaptive
open SigabaNeo CSM NonceSealTape NonceRouteWorkspace NonceRouteHandler NonceRouteTransition

def answerCap (R tag : ℕ) := 2*(R+tag)+2

noncomputable def machine (p : AEAD.Params) (R : ℕ) (M : NonceMAC.Params)
    (J : Impl NonceMAC.sig) (km : List Bool) (A : Machine 1) : Machine 1 :=
  let H := handler p A.time R M J km
  InlineFwd.fwdMachine (fun _ : Fin 1 => H) A [] H.time (answerCap R (J.machine NonceMAC.Alg.sign).time)

def inv (p : AEAD.Params) (T : ℕ) (used : List (List Bool)) :=
  used.length ≤ T ∧ ∀ w ∈ used,w.length=p.nonceLen

theorem keeps {σ : Type} (p : AEAD.Params) (T R : ℕ) (M : NonceMAC.Params)
    (J : Impl NonceMAC.sig) (km : List Bool) (O : Fin 1 × W → StateT σ PMF W)
    (hR : ∀ w u, ∀ z ∈ (O (0,w) u).support,z.1.length ≤ R)
    (o : Fin 1) (q : W) (used : List W) (u : σ) (hs : inv p T used)
    (z : W × List W × σ) (hz : z ∈ (joint p T M J km O (o,q) (used,u)).support) :
    inv p T z.2.1 ∧ z.1.length ≤ answerCap R (J.machine NonceMAC.Alg.sign).time := by
  simp only [joint] at hz
  split at hz
  · obtain rfl : z=([],used,u) := by simpa using hz
    exact ⟨hs,Nat.zero_le _⟩
  · rename_i l r d iv e
    obtain ⟨_,room,hlen⟩ := fields _ _ _ _ _ _ _ _ e
    obtain ⟨w,hw,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    rw [PMF.support_map] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    have h₁ := hR _ _ _ hw
    have h₂ := ElGamalR.length_out1_le J NonceMAC.Alg.sign _ _ t ht
    exact ⟨⟨by simp; omega,by simpa using And.intro hlen hs.2⟩,by simp [GGM.length_encodeTuple',answerCap]; omega⟩

theorem run {σ : Type} (p : AEAD.Params) (R : ℕ) (M : NonceMAC.Params) (J : Impl NonceMAC.sig)
    (km : W) (A : Machine 1) (O : Fin 1 × W → StateT σ PMF W)
    (hR : ∀ w u, ∀ z ∈ (O (0,w) u).support,z.1.length ≤ R)
    (empty : ∀ u, O (0,[]) u = PMF.pure ([],u)) (x : W) (u : σ) :
    (machine p R M J km A).runWith O x u =
      (A.runWith (joint p A.time M J km O) x ([],u)).map (fun z => (z.1,z.2.2)) := by
  apply InlineFwd.runWith_fwdMachine _ A [] _ _ O encodeTuple (inv p A.time) _
  · intro _; rfl
  · intro o q used hq hs
    obtain rfl : o=0 := Subsingleton.elim .. 
    exact handler_law p A.time R M J km O hR empty q used hq hs.1 hs.2
  · intro o q used u _ hs z hz
    exact keeps _ _ _ _ _ _ O hR o q used u hs z hz
  · exact ⟨by simp,by simp⟩
  · rfl

noncomputable def workload (p : AEAD.Params) (T R : ℕ) (M : NonceMAC.Params)
    (J : Impl NonceMAC.sig) (km : W) :=
  let n := scale p T R M J km
  4*(nn (carrier 0)+4096*n)+4 + NonceRoutePrivacy.budget p T +
    NonceRouteSign.budget n (J.machine NonceMAC.Alg.sign).cost + answerCap R (J.machine NonceMAC.Alg.sign).time

theorem cost (p : AEAD.Params) (R : ℕ) (M : NonceMAC.Params)
    (J : Impl NonceMAC.sig) (km : W) (A : Machine 1) :
    (machine p R M J km A).cost ≤ RedJointCost.factorFor 1 1 * (workload p A.time R M J km)^20 * A.cost := by
  let T := A.time
  let n := scale p T R M J km
  let C := carrier n
  let P := NonceRoutePrivacy.pre p T
  let S := NonceRouteSign.machine n M J km
  let H := handler p T R M J km
  let Y := workload p T R M J km
  let B := 4*nn C+4+P.cost+S.cost
  have hp : P.cost ≤ NonceRoutePrivacy.budget p T := NonceRoutePrivacy.cost ..
  have hs : S.cost ≤ NonceRouteSign.budget n (J.machine NonceMAC.Alg.sign).cost :=
    NonceRouteSign.cost _ _ _ _ (by dsimp [n,scale]; omega) (by dsimp [n,scale]; omega) (by dsimp [n,scale]; omega)
  have he : nn C=nn (carrier 0)+4096*n := width_eq n
  have hB : B ≤ Y := by dsimp [B,Y,workload]; rw [he]; dsimp [n] at hs; omega
  have hT : T ≤ n := by dsimp [n,scale,NonceRoutePrivacy.span]; omega
  have hl : answerCap R (J.machine NonceMAC.Alg.sign).time ≤ Y := by dsimp [Y,workload]; omega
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

end Foundations.NonceRouteAdaptive
