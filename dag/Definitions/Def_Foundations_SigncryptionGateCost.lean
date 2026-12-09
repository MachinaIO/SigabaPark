import Definitions.Def_Foundations_SigncryptionGateMachine
import Definitions.Def_Foundations_SigncryptionAEPortCost

/-! # Uniform tape cost of the protected-AE identity gate
The parameter-independent coefficient includes the 24-tape port and all
native forwarding states. Every selection and public hash counts toward
the same client clock as the protected queries. -/
namespace Foundations.SigncryptionGateCost
open SigabaNeo Cslib ROM SigabaNeo.Tape SigabaNeo.Tape.Prog MRoutine
open SigncryptionGateTape SigncryptionGatePort SigncryptionGateMachine
def count (Q L : ℕ) := 5*Q+L+8
def scale (Q L : ℕ) := 1+L+60*(count Q L+14)+13+RejectionForward.work (count Q L) (budget Q L)+
  queryTime Q L+RejectionForward.work 1 (budget Q L)+1+RejectionForward.work 12 (budget Q L)

theorem resources {n : ℕ} (j : Fin n) (always select : Bool) (Q L : ℕ) :
    (port j always select Q L).time ≤ scale Q L ∧ Fintype.card (port j always select Q L).State ≤ scale Q L := by
  obtain ⟨p,f⟩ := counts always select Q L
  have sh := shape always select Q L
  have sp := DHM.size_le_of_loopFree sh.1.1
  have sf := DHM.size_le_of_loopFree sh.2.1
  have sn := DHM.size_le_of_loopFree (show (Prog.nop (20:Fin 24)).LoopFree from trivial)
  have mono {a b B : ℕ} (le : a≤b) : RejectionForward.work a B≤RejectionForward.work b B := Nat.mul_le_mul le (by omega)
  constructor
  · change RejectionForward.work _ _ + (max (queryTime Q L) (RejectionForward.work 1 _)+1)+RejectionForward.work _ _≤_
    have m := mono (B:=budget Q L) p
    have v := mono (B:=budget Q L) f
    dsimp only [scale,count];omega
  · rw [port,SigChallengeIDResponseCost.states]
    have one : (Prog.nop (20:Fin 24)).pcount=1 := rfl
    dsimp only [scale,count];omega

theorem gate (n : ℕ) (always select : Fin n → Bool) (L : ℕ) (A : Machine n) :
    (machine always select L A).cost≤HashSignS.factK n n (3^21+n+1)*(scale A.time L)^20*A.cost := by
  let H := ports always select A.time L
  let Y := scale A.time L
  let c := 3^21+n+1
  have one : 1≤Y := by dsimp [Y,scale];omega
  have big : Y≤Y^4 := Nat.le_self_pow (by decide) _
  have sum (f : Fin n → ℕ) (ok : ∀ j,f j≤Y) : ∑ j,f j≤c*Y^4 := by
    apply le_trans _ (Nat.mul_le_mul (show n≤c by dsimp [c];omega) big)
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => ok j)
  have cap := HashSignS.factor_gen H (∑ j,(H j).time) L 0 c Y one
    (sum _ fun j => (resources j (always j) (select j) ..).2)
    (sum _ fun j => (resources j (always j) (select j) ..).1)
    ((show L≤Y by dsimp [Y,scale];omega).trans (big.trans (Nat.le_mul_of_pos_left _ (by dsimp [c];omega)))) (by omega)
    (Nat.le_trans (show 3^21≤c by dsimp [c];omega) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0<Y))))
  exact (InlineFwd.cost_fwdMachine_le H A [] _ L).trans (Nat.mul_le_mul_right _ cap)
end Foundations.SigncryptionGateCost
