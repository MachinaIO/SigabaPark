import Definitions.Def_Foundations_NonceChallengeExchange

namespace Foundations.NonceChallengeAdaptive
open SigabaNeo Cslib CSM NonceSealTape NonceRouteWorkspace NonceChallengeExchange
open NonceChallengeWire (pre)

noncomputable def machine (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig)
    (R : ℕ) (key side : Bool) (A : Machine 1) : Machine 1 :=
  let H := handler p E J A.time R key side
  InlineFwd.fwdMachine (fun _ : Fin 1 => H) A [] H.time (R+(J.machine Cipher.Alg.enc).time)

theorem run {σ : Type} (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig)
    (R : ℕ) (key side : Bool) (A : Machine 1) (O : Fin 1 × W → StateT σ PMF W)
    (x : W) (u : σ) :
    (machine p E J R key side A).runWith O x u =
      (A.runWith (joint p E J A.time R key side O) x ([],u)).map (fun z => (z.1,z.2.2)) := by
  apply InlineFwd.runWith_fwdMachine _ A [] _ _ O encodeTuple (inv p A.time) _
  · intro _; rfl
  · intro o q used hq hs
    obtain rfl : o=0 := Subsingleton.elim ..
    exact transaction O p E J A.time R key side q used hq hs
  · intro o q used u hq hs z hz
    obtain ⟨v,_,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact ⟨(fields p A.time key side used q hq hs).2.2.2,
      (answer_length _ _ _ _ _ w hw).trans (Nat.add_le_add_right (List.length_take_le ..) _)⟩
  · exact ⟨by simp,by simp⟩
  · rfl

noncomputable def workload (p : NonceCipher.Params) (E : Cipher.Params) (T R e : ℕ) :=
  let n := scale p E T R e
  4*(nn (carrier 0)+4096*n)+4 + NonceChallengeWire.budget p T +
    NonceChallengeReply.budget n e + glueBudget n + R+e

theorem cost (p : NonceCipher.Params) (E : Cipher.Params) (J : Impl Cipher.sig)
    (R : ℕ) (key side : Bool) (A : Machine 1) :
    (machine p E J R key side A).cost ≤ RedJointCost.factorFor 1 1 *
      (workload p E A.time R (J.machine Cipher.Alg.enc).cost)^20 * A.cost := by
  let e := (J.machine Cipher.Alg.enc).cost
  let T := A.time
  let n := scale p E T R e
  let C := carrier n
  let P := pre p T key side
  let S := reply key E J n
  let H := handler p E J T R key side
  let Y := workload p E T R e
  let B := 4*nn C+4+P.cost+S.cost
  have hp : P.cost ≤ NonceChallengeWire.budget p T := NonceChallengeWire.cost ..
  have hs : S.cost ≤ NonceChallengeReply.budget n e+glueBudget n := by
    cases key
    · exact (NonceChallengeReply.direct_cost n).trans (Nat.le_add_left ..)
    · exact (NonceChallengeReply.cost E J n (by dsimp [n,scale];omega)).trans (Nat.le_add_right ..)
  have he : nn C=nn (carrier 0)+4096*n := width_eq n
  have hB : B ≤ Y := by dsimp [B,Y,workload]; rw [he]; dsimp [n] at hs; omega
  have hT : T ≤ n := by dsimp [n,scale,NonceChallengeWire.span]; omega
  have hR : R ≤ n := by dsimp [n,scale]; omega
  have hl : R+(J.machine Cipher.Alg.enc).time ≤ Y := by have hh : (J.machine Cipher.Alg.enc).time≤e := Machine.time_le_cost _; dsimp [Y,workload];omega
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

end Foundations.NonceChallengeAdaptive
