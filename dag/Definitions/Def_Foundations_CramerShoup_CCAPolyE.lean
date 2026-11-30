import Definitions.Def_Foundations_CramerShoup_CCA

/-!
# Accounting for a polynomial adversary-cost loss in the PKE hybrid

Only adversaries of cost below `2^λ` contribute a nontrivial bits obligation.
For these adversaries `c^(e+1) ≤ 2^(λ e) c`. This factor enters the security
conditions while the implementation cost retains its original polynomial.
-/

namespace Foundations

open SigabaNeo Cslib
open scoped ENNReal

namespace PKE

variable (p : Params) (impl : Impl sig)

theorem ccaSecure_of_hybrid_cost (ε : ℕ → ℝ) (hmono : Monotone ε) (F : ℕ → ℕ)
    (h1 : ∀ B : Machine 2, (outputsOne (ccaExp p impl true false B) -
      outputsOne (ccaExp p impl true true B)) ^ 2 ≤ ε B.cost)
    (hred : ∀ A : Machine 2, ∀ j < A.time, ∃ B : Machine 2, HybLaw p impl A j B ∧
      B.cost ≤ F A.cost)
    (hpar : ∀ c : ℕ, (c : ℝ) < 2 ^ p.secBits → 2 ^ p.secBits * ((c : ℝ) ^ 2 * ε (F c)) ≤ c) :
    CCASecure p impl := by
  intro A
  unfold IndistBits
  have m0 := outputsOne_mem' (ccaExp p impl false false A)
  have m1 := outputsOne_mem' (ccaExp p impl false true A)
  set x := outputsOne (ccaExp p impl false false A) - outputsOne (ccaExp p impl false true A)
  have hx1 : x ^ 2 ≤ 1 := by
    have : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg x, sq_abs x]
  by_cases hbig : (2 : ℝ) ^ p.secBits ≤ A.cost
  · nlinarith [sq_nonneg x]
  push Not at hbig
  have hred' : ∀ j, ∃ B : Machine 2, j < A.time → HybLaw p impl A j B ∧ B.cost ≤ F A.cost := by
    intro j
    by_cases hj : j < A.time
    · obtain ⟨B, hB, hBc⟩ := hred A j hj
      exact ⟨B, fun _ => ⟨hB, hBc⟩⟩
    · exact ⟨A, fun h => absurd h hj⟩
  choose B hBB using hred'
  have hB : ∀ j < A.time, HybLaw p impl A j (B j) := fun j hj => (hBB j hj).1
  have hBc : ∀ j < A.time, (B j).cost ≤ F A.cost := fun j hj => (hBB j hj).2
  have hle := advantage_le_sum p impl A B hB
  set y : ℕ → ℝ := fun j => |outputsOne (ccaExp p impl true false (B j)) -
    outputsOne (ccaExp p impl true true (B j))|
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range A.time) (f := y)
  have hy : ∀ j ∈ Finset.range A.time, y j ^ 2 ≤ ε (F A.cost) := by
    intro j hj
    simp only [y, sq_abs]
    exact (h1 (B j)).trans (hmono (hBc j (Finset.mem_range.mp hj)))
  have hsum : ∑ j ∈ Finset.range A.time, y j ^ 2 ≤ A.time * ε (F A.cost) := by
    have := Finset.sum_le_sum hy
    simpa using this
  have hT : (A.time : ℝ) ≤ A.cost := by exact_mod_cast (show A.time ≤ A.cost by unfold Machine.cost; omega)
  have hx2 : x ^ 2 ≤ (∑ j ∈ Finset.range A.time, y j) ^ 2 := by
    have h0 : 0 ≤ ∑ j ∈ Finset.range A.time, y j := Finset.sum_nonneg fun j _ => abs_nonneg _
    nlinarith [abs_nonneg x, sq_abs x]
  have hε : 0 ≤ ε (F A.cost) ∨ A.time = 0 := by
    by_cases h0 : A.time = 0
    · exact Or.inr h0
    · left
      have := (sq_nonneg _).trans (h1 (B 0))
      exact this.trans (hmono (hBc 0 (by omega)))
  have hp := hpar A.cost hbig
  have h2 : (0 : ℝ) < 2 ^ p.secBits := by positivity
  rcases hε with hε | h0
  · have key : x ^ 2 ≤ (A.cost : ℝ) ^ 2 * ε (F A.cost) := by
      calc x ^ 2 ≤ (∑ j ∈ Finset.range A.time, y j) ^ 2 := hx2
        _ ≤ A.time * (A.time * ε (F A.cost)) := by
            simp only [Finset.card_range] at hcs; nlinarith [Nat.cast_nonneg (α := ℝ) A.time]
        _ ≤ (A.cost : ℝ) ^ 2 * ε (F A.cost) := by
            have := mul_le_mul hT hT (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            nlinarith [Nat.cast_nonneg (α := ℝ) A.time]
    calc (2 : ℝ) ^ p.secBits * x ^ 2 ≤ 2 ^ p.secBits * ((A.cost : ℝ) ^ 2 * ε (F A.cost)) :=
          mul_le_mul_of_nonneg_left key h2.le
      _ ≤ A.cost := hp
  · have : ∑ j ∈ Finset.range A.time, y j = 0 := by rw [h0]; simp
    rw [this] at hx2
    have hx0 : x ^ 2 ≤ 0 := by simpa using hx2
    nlinarith [Nat.cast_nonneg (α := ℝ) A.cost]

end PKE

namespace CramerShoup

variable (C : Comp)

theorem ccaSecure_of_parts_polyE (hv : C.P.Valid) {secK zLen : ℕ}
    (hK : C.pK = ElGamal.kdfParams C.P secK zLen)
    (hWD : KDF.WellDefined C.pK C.h) (hlen : C.pC.keyLen = C.pK.zLen)
    (hdig : 2 ^ C.pH.digestLen ≤ C.P.q) (hHWD : TCRHash.WellDefined C.pH C.hH)
    (hM : ∀ a b : ℕ, a < C.P.q → b < C.P.q →
      TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a, C.P.elt b]))
    {impl : Impl PKE.sig} {D : PMF ℕ} {st : ℕ → Rest → List Bool} {t : ℕ}
    (hl : Laws C impl D st) (hD : ∀ a ∈ D.support, a < C.P.q)
    (hDc : ∀ a, D a ≤ ENNReal.ofReal (1 + C.P.q / 2 ^ t) * NumberKit.uniformZ C.P.q a) {k : ℕ}
    (hddh : DLog.ddh.HardAt C.P k) (htcr : TCRHash.TargetCollisionResistant C.pH C.hH)
    (hkdf : KDF.SecureKDF C.pK C.h) (hs : AE.OneCCASecure C.pC C.e) {N F M e : ℕ}
    (hNF : N * F ≤ M) (hM1 : 1 ≤ M) (hF : F ≤ M)
    (c1 : 2 ^ ((e + 3) * C.p.secBits + 7) * M ≤ 2 ^ k)
    (c2 : 2 ^ ((e + 3) * C.p.secBits + 7) * M ≤ 2 ^ C.pH.secBits)
    (c3 : 2 ^ ((e + 3) * C.p.secBits + 7) * M ≤ 2 ^ C.pK.secBits)
    (c4 : 2 ^ ((e + 3) * C.p.secBits + 6) * M ≤ 2 ^ C.pC.secBits)
    (c5 : 2 ^ (C.p.secBits + 8) * C.P.q ≤ 2 ^ t) (c6 : 2 ^ ((e + 2) * C.p.secBits + 9) * M ≤ C.P.q)
    (hred : ∀ B : Machine 2, ∃ (Bd Bk : Bool → Machine) (Bt : Bool → Machine 1) (Bs : Machine 2),
      (∀ b, DDHLaw C b B D (Bd b)) ∧ (∀ b, TCRLaw C b B D (Bt b)) ∧
      (∀ b, KDFLaw C b B D (Bk b)) ∧ CipherLaw C B D Bs ∧
      (∀ b, (Bd b).cost ≤ N * B.cost) ∧ (∀ b, (Bt b).cost ≤ N * B.cost) ∧
      (∀ b, (Bk b).cost ≤ N * B.cost) ∧ Bs.cost ≤ N * B.cost)
    (hhyb : ∀ A : Machine 2, ∀ j < A.time, ∃ B : Machine 2, PKE.HybLaw C.p impl A j B ∧
      B.cost ≤ F * A.cost ^ (e + 1)) :
    PKE.CCASecure C.p impl := by
  have hc : (1 : ℝ) ≤ 1 + C.P.q / 2 ^ t := by
    have : (0 : ℝ) ≤ C.P.q / 2 ^ t := by positivity
    linarith
  have hS0 : (0 : ℝ) ≤ 2 / 2 ^ k + 2 / 2 ^ C.pH.secBits + 2 / 2 ^ C.pK.secBits +
      1 / 2 ^ C.pC.secBits := by positivity
  let scale := 2 ^ (C.p.secBits * e)
  have hscale : 1 ≤ scale := by exact Nat.one_le_pow _ _ (by decide)
  have shift (a b : ℕ) :
      2 ^ (a * C.p.secBits + b) * (M * scale) =
        2 ^ ((e + a) * C.p.secBits + b) * M := by
    dsimp [scale]
    rw [show (e + a) * C.p.secBits + b = (a * C.p.secBits + b) + C.p.secBits * e by ring,
      pow_add (2 : ℕ) (a * C.p.secBits + b)]
    ring
  have hpar := hpar_of_conditions (N := N) (F := F * scale) (M := M * scale)
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hNF)
    (by simpa using Nat.mul_le_mul hM1 hscale)
    (Nat.mul_le_mul_right _ hF) (by rw [shift]; exact c1) (by rw [shift]; exact c2)
    (by rw [shift]; exact c3) (by rw [shift]; exact c4) c5 (by rw [shift]; exact c6)
  refine PKE.ccaSecure_of_hybrid_cost C.p impl _ (eps_mono (N := N) (q := C.P.q) hS0 hc)
    (fun c => F * c ^ (e + 1)) (fun B => ?_) hhyb ?hpar
  case hpar =>
    intro c hsmall
    have hn : c ≤ 2 ^ C.p.secBits := by exact_mod_cast hsmall.le
    have hpow : c ^ e ≤ scale := by
      dsimp [scale]; rw [pow_mul]; exact Nat.pow_le_pow_left hn _
    have hcost : F * c ^ (e + 1) ≤ F * scale * c := by
      rw [pow_succ, ← Nat.mul_assoc]; gcongr
    exact le_trans (by gcongr; exact eps_mono hS0 hc hcost) (hpar c hsmall)
  obtain ⟨Bd, Bk, Bt, Bs, hBd, hBt, hBk, hBs, cBd, cBt, cBk, cBs⟩ := hred B
  exact oneCCA_sq_le C hv hK hWD hlen hdig hHWD hM hl hD hc hDc hddh htcr hkdf hs N B Bd Bk Bt Bs
    hBd hBt hBk hBs cBd cBt cBk cBs

end CramerShoup

end Foundations
