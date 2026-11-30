import Definitions.Def_Foundations_LinearSigma_Assembly
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! # Resource bound and statistical security of the generic linear construction -/
namespace Foundations.LinearSigma.Generic
open SigabaNeo Cslib
variable {q n t : ℕ} [Fact q.Prime] {V Y : Type} [AddCommGroup V] [Module (ZMod q) V] [Nonempty Y]
variable {M : Model q (Vec q n) V Y} {p : SigmaProtocol.Params} (K : Arithmetic M t p)

def inputSize := base K + operationsCost K

/-- A parameter-only polynomial dominating one pipeline stage. -/
def major (s : ℕ) :=
  let b := 16*(s+1)
  1 + charge b (s + TDFExchange.routeK*(s+1)^4) +
    500000*(TDFExchange.routeK*(b+1)^4) + 500000*(TDFExchange.routeK*(s+1)^4)

theorem factor_major : factor K ≤ major (inputSize K) := by
  have h₁ : base K ≤ inputSize K := Nat.le_add_right .. 
  have h₂ : operationsCost K ≤ inputSize K := Nat.le_add_left ..
  have h₃ : t*n ≤ inputSize K := by unfold inputSize base; omega
  unfold factor major charge room operandCost Carry.onFirstFactor TDFExchange.cap
  dsimp only
  gcongr

theorem size_polynomial : ∃ C d : ℕ, ∀ s, 5 * (major s)^8 ≤ C*(s+1)^d := by
  change MerkleBounds.Poly id (fun s => 5 * (major s)^8)
  let P := MerkleBounds.Poly (id : ℕ → ℕ)
  have varP : P (fun s => s) := MerkleBounds.linear (fun i => Nat.le_succ i)
  have plusP := varP.add (MerkleBounds.const 1)
  have bP := (MerkleBounds.const 16).mul plusP
  have bp := bP.add (MerkleBounds.const 1)
  have r := MerkleBounds.const (z := (id : ℕ → ℕ)) TDFExchange.routeK
  have r1 := r.mul (plusP.pow 4)
  have r2 := r.mul (bp.pow 4)
  have c := MerkleBounds.const (z := (id : ℕ → ℕ)) 500000
  have hcarry := ((MerkleBounds.const 4).mul ((MerkleBounds.const 32).mul bp)).add (MerkleBounds.const 15921400)
  have hcharge := (c.mul r2).mul (c.mul (hcarry.mul (varP.add r1)))
  exact (MerkleBounds.const 5).mul (((((MerkleBounds.const 1).add hcharge).add (c.mul r2)).add (c.mul r1)).pow 8)

theorem cost_bound : SigmaProtocol.cost (implementation K) ≤ 5 * (major (inputSize K))^8 := by
  let F := factor K
  have hF : 1 ≤ F := by unfold F factor; omega
  have raise {a : ℕ} (h : a ≤ 8) : F^a ≤ F^8 := Nat.pow_le_pow_right hF h
  have hv : (verifier K).cost ≤ F^8 := by
    have h := (Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul
      (Nat.mul_le_mul_left 500000 (TDFExchange.cost_router _ (show (guardRoute (base K)).weight ≤ 100 by change 4 ≤ 100; decide)))
      (verifyStage0_cost K))
    apply h.trans
    rw [show F^8 = F*F^7 by ring]
    exact Nat.mul_le_mul_right _ (by unfold F factor; omega)
  have each (a : Fin 5) : ((implementation K).machine a).cost ≤ F^8 := by
    fin_cases a
    · exact (commitStage0_cost K).trans (raise (by decide))
    · exact (respondStage0_cost K).trans (raise (by decide))
    · exact hv
    · exact (extractStage0_cost K).trans (raise (by decide))
    · exact (simulateStage0_cost K).trans (raise (by decide))
  calc
    _ ≤ ∑ _a : Fin 5, F^8 := Finset.sum_le_sum fun a _ => each a
    _ = 5*F^8 := by simp
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (factor_major K) _)

theorem statistical (h : n*q*2^p.secBits ≤ 2^t) : SigmaProtocol.SpecialSHVZK M.rel p (implementation K) := by
  apply shvzk (laws K)
  intro s f E
  have both := draws_shift t n s f E
  have le := Schnorr.div_le_eps (le_refl _) h
  rw [Nat.cast_mul,mul_div_assoc] at le
  exact ⟨both.1.trans (add_le_add_right le _),both.2.trans (add_le_add_right le _)⟩

end Foundations.LinearSigma.Generic
