import Definitions.Def_Foundations_RejectionCICalls

/-! Boneh–Shoup Theorem 9.1, equation (9.3), in the concrete Foundations
experiments. The advantage inequality preserves the encryption-query budget
of both wrappers, including Qe = 1. The bit bound uses only CPA and CI
assumptions for machines within that same encryption budget. -/
namespace Foundations.RejectionCITheorem
open SigabaNeo Cslib RejectionGuess RejectionCISecurity

def CPA (p : Cipher.Params) (impl : Impl AE.sig) (Qe : ℕ) : Prop :=
  ∀ B : Machine 1, (B.machine.runOracle B.time (Cipher.paramsWord p)).IsQueryBounded Qe →
    IndistBits p.secBits B.cost (outputsOne (CPACipher.cpaExp p (AE.enc p impl) false B))
      (outputsOne (CPACipher.cpaExp p (AE.enc p impl) true B))

def CI (p : Cipher.Params) (impl : Impl AE.sig) (Qe : ℕ) : Prop :=
  ∀ B : Machine 1, (B.machine.runOracle B.time (Cipher.paramsWord p)).IsQueryBounded Qe →
    WinBits p.secBits B.cost (prob (AE.ciExp p impl B) (fun x => x = true))

theorem restricted_bits (p : Cipher.Params) (impl : Impl AE.sig) (one : Bool) (A : Machine 2) (Qe n : ℕ)
    (hQ : OracleComp.IsCostBounded charge (A.machine.runOracle A.time (Cipher.paramsWord p)) n)
    (he : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) RejectionCICalls.price)
      (A.machine.runOracle A.time (Cipher.paramsWord p)) Qe)
    (hp : CPA p impl Qe) (hi : CI p impl Qe) :
    let Te := (impl.machine AE.Alg.enc).time
    ∃ j < max n 1, |outputsOne (AE.ccaExp p impl one false A) - outputsOne (AE.ccaExp p impl one true A)| ≤
      Real.sqrt ((RejectionCPA.factor p A.time Te * A.cost : ℕ) / (2:ℝ)^p.secBits) +
      2*n*((RejectionCICost.factor p one Te A j * A.cost : ℕ) / (2:ℝ)^p.secBits) := by
  dsimp only
  let Te := (impl.machine AE.Alg.enc).time
  obtain ⟨b,j,hj,h⟩ := equation p impl one A n hQ
  refine ⟨j,hj,h.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity)))⟩
  · let C := RejectionCPA.machine p one Te A
    have hc := (RejectionCPA.cost_le p one Te A).trans
      (Nat.mul_le_mul_right _ (RejectionCPA.costFactor_le p one A.time Te))
    have hcap : (C.cost : ℝ) ≤ (RejectionCPA.factor p A.time Te * A.cost : ℕ) := by exact_mod_cast hc
    have hh := hp C (RejectionCICalls.cpa p one Te A _ Qe he)
    change (2:ℝ)^p.secBits * (cpa p impl one A false - cpa p impl one A true)^2 ≤ C.cost at hh
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using hh.trans hcap
  · let C := RejectionCIMachine.machine p one b Te A j
    have hc := RejectionCICost.cost p one b Te A j
    have hcap : (C.cost : ℝ) ≤ (RejectionCICost.factor p one Te A j * A.cost : ℕ) := by exact_mod_cast hc
    have hh := hi C (RejectionCICalls.ci p one b Te A j _ Qe he)
    change (2:ℝ)^p.secBits * ci p impl one A b j ≤ C.cost at hh
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using hh.trans hcap

end Foundations.RejectionCITheorem
