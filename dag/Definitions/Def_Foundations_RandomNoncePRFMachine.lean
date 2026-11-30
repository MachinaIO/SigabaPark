import Definitions.Def_Foundations_RandomNoncePRFTape

namespace Foundations.RandomNoncePRFMachine
open SigabaNeo Turing Cslib CSM NonceRouteWorkspace NonceSealTape RandomNoncePRFTape

noncomputable def raw (E : Cipher.Params) (J : Impl Cipher.sig) (v R : ℕ) (b : Bool) (A : Machine 1) :=
  let H := handler E J A.time v R b
  InlineFwd.fwdMachine (fun _ : Fin 1 => H) A [] H.time (answerCap v (J.machine Cipher.Alg.enc).time)

theorem run {σ : Type} (E : Cipher.Params) (J : Impl Cipher.sig) (v R : ℕ) (b : Bool) (A : Machine 1)
    (O : Fin 1 × W → StateT σ PMF W) (x : W) (u : σ) :
    (raw E J v R b A).runWith O x u =
      (A.runWith (joint E J v R b O) x ((),u)).map fun z => (z.1,z.2.2) := by
  apply InlineFwd.runWith_fwdMachine _ A [] _ _ O (fun _ : Unit => []) (fun _ => True) _
  · intro _;rfl
  · rintro o q ⟨⟩ hq _
    obtain rfl : o=0 := Subsingleton.elim ..
    exact transaction O E J A.time v R b q hq
  · intro op q s t hq hs z hz
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨a,ha,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact ⟨trivial,(bounds E J v R _ x hx a.1 r hr).1⟩
  · trivial
  · rfl

noncomputable def work (E : Cipher.Params) (T v R e : ℕ) :=
  let n := scale E T v R e
  4*(nn (carrier 0)+4096*n)+4+RandomNonceChallengeTape.budget E T v+RandomNonceResponseTape.budget n e+
    answerCap v e

theorem raw_cost (E : Cipher.Params) (J : Impl Cipher.sig) (v R : ℕ) (b : Bool) (A : Machine 1) :
    (raw E J v R b A).cost≤RedJointCost.factorFor 1 1*(work E A.time v R (J.machine Cipher.Alg.enc).cost)^20*A.cost := by
  let T := A.time
  let e := (J.machine Cipher.Alg.enc).cost
  let n := scale E T v R e
  let C := carrier n
  let P := RandomNonceChallengeTape.pre E T v b
  let S := RandomNonceResponseTape.post E J n
  let B := 4*nn C+4+P.cost+S.cost
  let H := handler E J T v R b
  let Y := work E T v R e
  have hp : P.cost≤RandomNonceChallengeTape.budget E T v := RandomNonceChallengeTape.cost ..
  have hs : S.cost≤RandomNonceResponseTape.budget n e := RandomNonceResponseTape.cost _ _ _ (by dsimp [n,scale];omega)
  have he : nn C=nn (carrier 0)+4096*n := width_eq n
  have hB : B≤Y := by dsimp only [B,Y,work];rw [he];change _ ≤ 4*(nn (carrier 0)+4096*n)+4+RandomNonceChallengeTape.budget E T v+RandomNonceResponseTape.budget n e+answerCap v e;omega
  have h₁ : 1≤Y := by dsimp [B] at hB;omega
  have hT : T≤n := by dsimp [n,scale,RandomNonceChallengeTape.span];omega
  have hx : H.time≤1000000*Y^2 ∧ Fintype.card H.State≤1000000*Y^2 :=
    RedJointCost.exchange C (ops:=1) 0 (padded P S) P S (pad_left ..) (pad_right ..) T R B Y false
      h₁ (by dsimp [B] at hB;omega) (by dsimp [B] at hB;omega) hB
      (by dsimp [B] at hB;omega) (by dsimp [B] at hB;omega)
  have hk : 3^max P.tapes S.tapes ≤ Y := by
    rcases le_total P.tapes S.tapes with h|h
    · rw [max_eq_right h];have := EtMR.pow_tapes_le S;dsimp [B] at hB;omega
    · rw [max_eq_left h];have := EtMR.pow_tapes_le P;dsimp [B] at hB;omega
  have he' : (J.machine Cipher.Alg.enc).time≤e := Machine.time_le_cost _
  have hl : answerCap v (J.machine Cipher.Alg.enc).time≤Y := by dsimp [Y,work,answerCap];omega
  apply (InlineFwd.cost_fwdMachine_le ..).trans
  exact Nat.mul_le_mul_right _ (RedJointCost.factorFor_le (fun _ : Fin 1 => H) _ _ Y h₁ hk (fun _ => hx.2) hx.1 hl)

noncomputable def machine (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (b : Bool) (A : Machine 1) :=
  (raw E J F.inLen F.outLen b A).fixInput (Cipher.paramsWord (RandomNonceCipher.params s F E))

theorem cost (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (J : Impl Cipher.sig) (b : Bool) (A : Machine 1) :
    (machine s F E J b A).cost≤fixFactor (Cipher.paramsWord (RandomNonceCipher.params s F E)).length *
      (RedJointCost.factorFor 1 1*(work E A.time F.inLen F.outLen (J.machine Cipher.Alg.enc).cost)^20*A.cost) :=
  (Machine.cost_fixInput_le ..).trans (Nat.mul_le_mul_left _ (raw_cost ..))

end Foundations.RandomNoncePRFMachine
