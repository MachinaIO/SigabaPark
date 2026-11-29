import Definitions.Def_Open_HighSparkGapSVP_V2

namespace OpenProblems.HighSparkDescription
open HighSparkGapSVP_V2

/-- A gate occupies three ordered fields: its opcode and at most two operands. -/
def gateFields {I w : ℕ} : SmallGate I w → Fin 3 → ℕ
  | .const0 => ![0, 0, 0]
  | .const1 => ![1, 0, 0]
  | .input i => ![2, i.val, 0]
  | .add i j => ![3, i.val, j.val]
  | .sub i j => ![4, i.val, j.val]
  | .mul i j => ![5, i.val, j.val]

theorem gateFields_injective {I w : ℕ} : Function.Injective (@gateFields I w) := by
  intro x y e
  have h0 := congrFun e 0
  have h1 := congrFun e 1
  have h2 := congrFun e 2
  cases x <;> cases y <;> simp_all [gateFields, Fin.ext_iff]

theorem gateFields_lt {I w K : ℕ} (h6 : 6 ≤ K) (hI : I ≤ K) (hw : w ≤ K)
    (g : SmallGate I w) (j : Fin 3) : gateFields g j < K := by
  cases g <;> fin_cases j <;> simp [gateFields] <;> omega

/-- Records retain the order of the gates in the original straight-line program. -/
def wireFields {I s : ℕ} : SmallConstWires I s → Fin s → Fin 3 → ℕ
  | .empty => Fin.elim0
  | .snoc p g => Fin.snoc (α := fun _ => Fin 3 → ℕ) (wireFields p) (gateFields g)

theorem wireFields_injective {I s : ℕ} : Function.Injective (@wireFields I s) := by
  intro x
  induction x with
  | empty => intro y _; cases y; rfl
  | snoc p g ih =>
    intro y h
    cases y with
    | snoc p' g' =>
      have he := Fin.snoc_inj.mp h
      rw [ih he.1, gateFields_injective he.2]

theorem wireFields_lt {I s K : ℕ} (h6 : 6 ≤ K) (hI : I ≤ K) (hw : s ≤ K)
    (p : SmallConstWires I s) (k : Fin s) (j : Fin 3) : wireFields p k j < K := by
  induction p with
  | empty => exact Fin.elim0 k
  | snoc p g ih =>
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa [wireFields] using gateFields_lt h6 hI (by omega) g j
    · simpa [wireFields] using ih (by omega) i

/-- The bit addresses reserve three fixed-width fields per gate and one per output. -/
abbrev BitAddress (S O b : ℕ) := (Fin S × Fin 3 × Fin b) ⊕ (Fin O × Fin b)

/-- Serialize syntax and output selectors by their ordinary binary digits. -/
def serialize {I O S : ℕ} (b : ℕ) (c : SmallConstCircuit I O S) : BitAddress S O b → Bool
  | .inl (k, j, t) => (wireFields c.wires k j).testBit t.val
  | .inr (o, t) => (c.outputs o).val.testBit t.val

theorem bounded_word_injective {a c b : ℕ} (ha : a < 2 ^ b) (hc : c < 2 ^ b)
    (same : ∀ t : Fin b, a.testBit t.val = c.testBit t.val) : a = c := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < b
  · exact same ⟨i,h⟩
  · have hp : 2 ^ b ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hp), Nat.testBit_lt_two_pow (hc.trans_le hp)]

theorem serialize_injective {I O S b : ℕ} (h6 : 6 ≤ 2 ^ b) (hI : I ≤ 2 ^ b)
    (hS : S ≤ 2 ^ b) : Function.Injective (@serialize I O S b) := by
  intro ⟨w, o⟩ ⟨v, p⟩ h
  have hw : w = v := by
    apply wireFields_injective
    funext k j
    exact bounded_word_injective (wireFields_lt h6 hI hS w k j) (wireFields_lt h6 hI hS v k j)
      (fun t => congrFun h (.inl (k, j, t)))
  have ho : o = p := by
    funext k
    apply Fin.ext
    exact bounded_word_injective ((o k).isLt.trans_le hS) ((p k).isLt.trans_le hS)
      (fun t => congrFun h (.inr (k, t)))
  rw [hw, ho]


/-- Flatten the bit addresses into a contiguous sequence, placing the output table last. -/
def addressEquiv (S O b : ℕ) : BitAddress S O b ≃ Fin (S * (3 * b) + O * b) :=
  (Equiv.sumCongr (((Equiv.refl (Fin S)).prodCongr finProdFinEquiv).trans finProdFinEquiv)
    finProdFinEquiv).trans finSumFinEquiv

/-- The entire circuit description as a fixed-length Boolean word. -/
def encode {I O S : ℕ} (b : ℕ) (c : SmallConstCircuit I O S) :
    Fin (S * (3 * b) + O * b) → Bool :=
  fun k => serialize b c ((addressEquiv S O b).symm k)

theorem encode_injective {I O S b : ℕ} (h6 : 6 ≤ 2 ^ b) (hI : I ≤ 2 ^ b)
    (hS : S ≤ 2 ^ b) : Function.Injective (@encode I O S b) := by
  intro c d h
  apply serialize_injective h6 hI hS
  funext a
  simpa [encode] using congrFun h (addressEquiv S O b a)

/-- The width accommodates every input index and gate number under the stated size caps. -/
def fieldWidth (n : ℕ) := 6 + 4 * (n.log2 + 1)

end OpenProblems.HighSparkDescription
