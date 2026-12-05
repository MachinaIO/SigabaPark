import Definitions.Def_Foundations_MultiKeyAdaptiveTape

namespace Foundations.MultiKeyFixedIndex
open SigabaNeo CSM NonceSealTape NonceRouteWorkspace MultiKeyAdaptiveTape MultiKeyExchangeTape

noncomputable def machine (p : Cipher.Params) (I : Impl Cipher.sig) (R j : ℕ) (A : Machine 1) :=
  let T := A.time
  let n := scale p T R (I.machine Cipher.Alg.enc).cost
  let H := handler p I T R
  InlineFwd.fwdMachine (fun _ : Fin 1 => H) A (MultiKeyScheduleTape.instructions j 0 T) H.time n

theorem run {σ : Type} (p : Cipher.Params) (I : Impl Cipher.sig) (R j : ℕ) (A : Machine 1)
    (O : Fin 1 × W → StateT σ PMF W) (x : W) (u : σ) :
    (machine p I R j A).runWith O x u =
      (A.runWith (joint p I R O) x (MultiKeyScheduleTape.instructions j 0 A.time,u)).map
        (fun z => (z.1,z.2.2)) := by
  apply InlineFwd.runWith_fwdMachine _ A _ _ _ O id (fun s : W => s.length≤2*A.time) _
  · intro _;rfl
  · intro o q s hq hs
    obtain rfl : o=0 := Subsingleton.elim ..
    exact transaction O p I A.time R q s hq hs
  · intro o q s u hq hs z hz
    obtain ⟨w,_,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact (fits p I A.time R q s _ hq hs (List.length_take_le ..) v hv).symm
  · simp
  · rfl

noncomputable def work (p : Cipher.Params) (T R e : ℕ) :=
  let n := scale p T R e
  4*(nn (carrier 0)+4096*n)+4+500000*glueBudget n*glueBudget n+postBudget p T n e+n

noncomputable def budget (p : Cipher.Params) (T R e : ℕ) :=
  (RedJointCost.factorFor 1 1*(work p T R e)^20+4*T)*InlineFwd.wsFactor (2*T)

theorem cost (p : Cipher.Params) (I : Impl Cipher.sig) (R j : ℕ) (A : Machine 1) :
    (machine p I R j A).cost ≤ budget p A.time R (I.machine Cipher.Alg.enc).cost*A.cost := by
  let T := A.time
  let e := (I.machine Cipher.Alg.enc).cost
  let n := scale p T R e
  let C := carrier n
  let P := prepare n
  let S := reply p I T n
  let H := handler p I T R
  let Y := work p T R e
  let B := 4*nn C+4+P.cost+S.cost
  have hp : P.cost ≤ 500000*glueBudget n*glueBudget n := pre_cost _
  have hs : S.cost ≤ postBudget p T n e := post_cost ..
  have he : nn C=nn (carrier 0)+4096*n := width_eq n
  have hB : B≤Y := by dsimp only [B,Y,work];rw [he];change _ ≤ 4*(nn (carrier 0)+4096*n)+4+500000*glueBudget n*glueBudget n+postBudget p T n e+n;omega
  have hl : n≤Y := by dsimp [Y,work,n];omega
  have hT : T≤n := by dsimp [n,scale];omega
  have h₁ : 1≤Y := by dsimp [B] at hB;omega
  have hx : H.time≤1000000*Y^2 ∧ Fintype.card H.State≤1000000*Y^2 :=
    RedJointCost.exchange C (ops:=1) 0 (padded P S) P S (pad_left ..) (pad_right ..) T R B Y false
      h₁ (by dsimp [B] at hB;omega) (by dsimp [B] at hB;omega) hB
      (by dsimp [B] at hB;omega) (by dsimp [B] at hB;omega)
  have hk : 3^max P.tapes S.tapes ≤ Y := by
    rcases le_total P.tapes S.tapes with h|h
    · rw [max_eq_right h];have := EtMR.pow_tapes_le S;dsimp [B] at hB;omega
    · rw [max_eq_left h];have := EtMR.pow_tapes_le P;dsimp [B] at hB;omega
  let Hs := fun _ : Fin 1 => H
  have hf := RedJointCost.factorFor_le Hs H.time n Y h₁ hk (fun _ => hx.2) hx.1 hl
  have small : InlineFwd.fwdFactor0 Hs H.time n 0 ≤ RedJointCost.factorFor 1 1*Y^20 :=
    (Nat.le_mul_of_pos_right _ (by decide : 0<InlineFwd.wsFactor 0)).trans hf
  have large : InlineFwd.fwdFactor0 Hs H.time n (2*T) ≤ RedJointCost.factorFor 1 1*Y^20+4*T := by
    unfold InlineFwd.fwdFactor0 at small ⊢
    omega
  apply (InlineFwd.cost_fwdMachine_le ..).trans
  rw [MultiKeyScheduleTape.length_instructions]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ large)

end Foundations.MultiKeyFixedIndex
