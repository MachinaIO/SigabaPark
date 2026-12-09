import Definitions.Def_Foundations_GeneralLamportBound
import Definitions.Def_Foundations_SequenceBudgets

/-! Boneh–Shoup Theorem 14.2. A key is a single PRF seed and the signature
contains only the entries selected by the message. For varying finite
experiments, polynomially many positions and negligible success of the two
explicit wrappers give negligible one-time forgery success. -/
namespace Foundations.GeneralLamport

def keyPair {K X Y : Type} {n : ℕ} (f : X → Y) (F : K → Fin n → X) (k : K) :
    Public n Y × K := (f ∘ F k,k)
def signature {K M X : Type} {n : ℕ} (P : M → Finset (Fin n)) (F : K → Fin n → X) (k : K)
    (m : M) : {i // i ∈ P m} → X := fun i => F k i

theorem correct {K M X Y : Type} {n : ℕ} (P : M → Finset (Fin n)) (f : X → Y)
    (F : K → Fin n → X) (k : K) (m : M) :
    accepts (P := P) f (keyPair f F k).1 ⟨m,signature P F (keyPair f F k).2 m⟩ :=
  fun _ => rfl

theorem reveals_signature {K M X : Type} {n : ℕ} (P : M → Finset (Fin n)) (F : K → Fin n → X)
    (k : K) (m : M) (i : Fin n) :
    sign P (some m) (F k) i = if hi : i ∈ P m then some (signature P F k m ⟨i,hi⟩) else none := by
  by_cases hi : i ∈ P m <;> simp [sign,revealed,signature,hi]

structure Experiment where
  Msg : Type
  Word : Type
  Image : Type
  Key : Type
  Coins : Type
  n : ℕ
  [decMsg : DecidableEq Msg]
  [decImage : DecidableEq Image]
  [messages : Nontrivial Msg]
  [words : Fintype Word]
  [keys : Fintype Key]
  [coins : Fintype Coins]
  [wordNonempty : Nonempty Word]
  [keyNonempty : Nonempty Key]
  [coinNonempty : Nonempty Coins]
  [positions : NeZero n]
  P : Msg → Finset (Fin n)
  free : Free P
  f : Word → Image
  F : Key → Fin n → Word
  A : Coins → Attacker P Word Image

namespace Experiment
attribute [local instance] decMsg decImage messages words keys coins wordNonempty keyNonempty coinNonempty positions
variable (q : Experiment)

noncomputable def forgeProb : ℝ := keyed q.P q.f q.F q.A
noncomputable def invertProb : ℝ := owAdv q.P q.f q.A
noncomputable def distinguishAdv : ℝ := prfAdv q.P q.f q.F q.A

theorem bounded : q.forgeProb ≤ q.n * q.invertProb + q.distinguishAdv := by
  unfold forgeProb invertProb distinguishAdv
  exact_mod_cast advantage q.P q.free q.f q.F q.A

theorem nonneg : 0 ≤ q.forgeProb := by unfold forgeProb keyed;positivity
end Experiment

theorem secure (q : ℕ → Experiment) (hN : SequenceBudgets.PolyBounded (fun t => ((q t).n : ℝ)))
    (hOW : DecayBudget.Small (fun t => (q t).invertProb))
    (hPRF : DecayBudget.Small (fun t => (q t).distinguishAdv)) :
    DecayBudget.Small (fun t => (q t).forgeProb) := by
  let n := fun t => ((q t).n : ℝ)
  let ow := fun t => (q t).invertProb
  let prf := fun t => (q t).distinguishAdv
  have hmul : DecayBudget.Small (n*ow) := (SequenceBudgets.closure ow prf n n hOW hPRF hN hN).2.2.2
  have hsum := (SequenceBudgets.closure (n*ow) prf n n hmul hPRF hN hN).1
  intro d hd
  filter_upwards [hsum d hd] with t ht
  have h := (q t).bounded
  have hb : |(q t).forgeProb| ≤ |((n*ow)+prf) t| :=
    by rw [abs_of_nonneg (q t).nonneg];exact h.trans (le_abs_self _)
  exact (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (Nat.cast_nonneg t) _)).trans_lt ht

end Foundations.GeneralLamport
