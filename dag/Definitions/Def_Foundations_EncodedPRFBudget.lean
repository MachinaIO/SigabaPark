import Definitions.Def_Foundations_EncodedPRFForward
import Definitions.Def_Foundations_RejectionBudget

/-! # A uniform cost for the single-query PRF encoder wrapper
The host and source each have one oracle channel. Six fixed handler tapes suffice.
All coefficients are independent of the adversary and the supplied tape program. -/
namespace Foundations.EncodedPRFForward
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open RejectionForward (work)

def count (P : Prog 6) (B L : ℕ) := pcount P + 5*B + L + 10

def timeCap (P : Prog 6) (T B L : ℕ) :=
  2 * work (count P B L) (cap T B L) + queryTime B L

def factor (P : Prog 6) (T B L : ℕ) :=
  let Z := 120*count P B L+24
  (24*(360*3^7*(Z+4)*(42+Z)+(timeCap P T B L+2*L+30))+1)*6

theorem cost_le (P : Prog 6) (A : Machine 1) (B L : ℕ) (hl : P.LoopFree) (hc : P.CoinFree) :
    (reduction P A B L).cost ≤ factor P A.time B L * A.cost := by
  let T := A.time
  let C := count P B L
  let H := fun _ : Fin 1 => handler P T B L
  let Z := 120*C+24
  have h₁ : pcount (prepare P B L) ≤ C := by
    simp [C,count,prepare,pcount,pcount_frmN,DHM.pcount_emitW]; omega
  have h₂ : pcount post ≤ C := by simp [C,post,count,pcount]
  obtain ⟨hf,_⟩ := shape P B L hl hc
  have hp : post.LoopFree := ⟨trivial,trivial,trivial⟩
  have ht (p : Prog 6) (h : p.LoopFree) (h' : pcount p ≤ C) :
      p.timeBoundT (fun _ => cap T B L) ≤ work C (cap T B L) :=
    (timeBoundT_le_pcount _ h _ (fun _ => le_refl _)).trans (Nat.mul_le_mul h' (by omega))
  have hT : clock P T B L ≤ timeCap P T B L := by
    have := ht _ hf h₁
    have := ht _ hp h₂
    unfold clock timeCap
    dsimp [C] at *; omega
  let z := 1 + ∑ o, (9 + (InlineFwd.H₀ H o).states)
  have hz : z ≤ Z := by
    have hs (o : Fin 1) : (InlineFwd.H₀ H o).states = Fintype.card (H o).State+1 :=
      Fintype.card_option
    simp only [z,Fin.sum_univ_one]
    rw [hs]
    have card : Fintype.card (H 0).State = (prepare P B L).size+12+post.size :=
      states_seqQ (ops' := 1) (.prog (prepare P B L)) 0 RejectionForward.ports (.prog post) (clock P T B L)
    rw [card]
    have := DHM.size_le_of_loopFree hf
    have := DHM.size_le_of_loopFree hp
    unfold Z; omega
  have hsz : Nat.size z ≤ Z := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hz
  have hD : linDescFactor (InlineFwd.H₀ H) ≤ 360*3^7*(Z+4)*(42+Z) := by
    change 360*3^7*(z+4)*(42+Nat.size z) ≤ _
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  apply (InlineFwd.cost_fwdMachine_le H A [] (clock P T B L) L).trans
  apply Nat.mul_le_mul_right
  change (InlineFwd.chanFactor 1 * (linDescFactor (InlineFwd.H₀ H) +
    (clock P T B L+2*L+4*1+22)) + 1)*InlineFwd.wsFactor 0 ≤ _
  have hw : InlineFwd.wsFactor 0 = 6 := by decide
  rw [hw]
  change _ ≤ (24*(360*3^7*(Z+4)*(42+Z)+(timeCap P T B L+2*L+30))+1)*6
  exact Nat.mul_le_mul_right 6 (Nat.add_le_add_right (Nat.mul_le_mul
    (by decide : InlineFwd.chanFactor 1 ≤ 24) (by omega)) 1)

end Foundations.EncodedPRFForward
