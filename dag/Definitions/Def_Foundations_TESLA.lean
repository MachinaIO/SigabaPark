import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-! # TESLA delayed-disclosure broadcast authentication

Boneh–Shoup §14.7, pp. 604–606. The receiver uses its local slot to buffer a
packet before disclosure. The next authenticated chain value validates the
disclosed MAC key, after which the buffered packet can be verified. The gap
parameter also handles missed disclosures relative to a previously trusted key. -/
namespace Foundations.TESLA

variable {K M T : Type*}

structure Pending (M T : Type*) where
  slot : ℕ
  message : M
  tag : T
deriving DecidableEq

def receive (now : ℕ) (packet : Pending M T) : Option (Pending M T) :=
  if packet.slot = now then some packet else none

def authenticate (step : K → K) (verify : K → M → T → Bool) (anchor : K) (gap : ℕ)
    (now : ℕ) (packet : Pending M T) (key : K) : Prop :=
  packet.slot < now ∧ 0 < gap ∧ step^[gap] key = anchor ∧ verify key packet.message packet.tag = true

def keyAt (step : K → K) (seed : K) (n slot : ℕ) := step^[n-slot] seed

theorem reject_late (now : ℕ) (p : Pending M T) (h : p.slot < now) :
    receive now p = none := by simp [receive,Nat.ne_of_lt h]

theorem honest (step : K → K) (sign : K → M → T) (verify : K → M → T → Bool)
    (hc : ∀ k m, verify k m (sign k m) = true) (seed : K) (n i j : ℕ)
    (hij : i < j) (hj : j ≤ n) (m : M) :
    let k := keyAt step seed n j
    let p : Pending M T := ⟨j,m,sign k m⟩
    receive j p = some p ∧ authenticate step verify (keyAt step seed n i) (j-i) (j+1) p k := by
  dsimp only
  refine ⟨by simp [receive],by simp,by omega,?_,hc ..⟩
  unfold keyAt
  rw [← Function.iterate_add_apply,show (j-i)+(n-j) = n-i by omega]

/-- The collision occurs on the two concrete chains supplied to the receiver.
The index counts forward from the disclosed keys toward the trusted anchor. -/
theorem merging (step : K → K) (a b : K) :
    ∀ gap, a ≠ b → step^[gap] a = step^[gap] b →
      ∃ i < gap, step^[i] a ≠ step^[i] b ∧ step (step^[i] a) = step (step^[i] b)
  | 0, hn, he => False.elim (hn he)
  | n+1, hn, he => by
    classical
    by_cases h : step^[n] a = step^[n] b
    · obtain ⟨i,hi,hne,eq⟩ := merging step a b n hn h
      exact ⟨i,by omega,hne,eq⟩
    · exact ⟨n,by omega,h,by simpa [Function.iterate_succ_apply'] using he⟩

/-- A forged buffered packet either verifies under the original undisclosed key
or exhibits distinct inputs with the same next key somewhere in the chain. -/
theorem collision_or_tag (step : K → K) (verify : K → M → T → Bool)
    (original claimed : K) (gap now : ℕ) (p : Pending M T)
    (ha : authenticate step verify (step^[gap] original) gap now p claimed) :
    verify original p.message p.tag = true ∨ ∃ x y, x ≠ y ∧ step x = step y := by
  classical
  by_cases hh : claimed = original
  · exact Or.inl (hh ▸ ha.2.2.2)
  · obtain ⟨i,_,hd,he⟩ := merging step claimed original gap hh ha.2.2.1
    exact Or.inr ⟨_,_,hd,he⟩

end Foundations.TESLA
