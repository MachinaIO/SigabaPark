/-
Portions adapted from CslibFrontier.Crypto.Primitives.BlockCipher.CBCMAC.
Copyright (c) 2026 Karn Seth. Released under the Apache 2.0 license.
-/
import Definitions.Def_Foundations_PrefixCBCExpansion
import Batteries.Tactic.OpenPrivate

/-! # Orient the first CBC internal collision by length and a fixed tie order -/
namespace Foundations.CBCOrderedWitness
open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal
open private cbcNodeSet cbcRevLastInput cbcNodeCollisionEvent mem_cbcNodeSet cbcNodeSet_suffix cbcNodeFresh cbcRevLastInput_singleton from CslibFrontier.Crypto.Primitives.BlockCipher.CBCMAC
variable {n : ℕ}

noncomputable def rank (u : List (BitString n)) : ℕ := by
  letI := Fintype.toEncodable (BitString n)
  exact Encodable.encode u

theorem rank_inj : Function.Injective (rank (n:=n)) := by
  letI := Fintype.toEncodable (BitString n)
  exact Encodable.encode_injective

def before (u v : List (BitString n)) : Prop :=
  u.length < v.length ∨ u.length=v.length ∧ rank u < rank v

theorem orientation {u v : List (BitString n)} (ne : u≠v) : before u v ∨ before v u := by
  have nr : rank u ≠ rank v := fun eq => ne (rank_inj eq)
  unfold before; omega

theorem asymmetric {u v : List (BitString n)} (a : before u v) : ¬before v u := by
  unfold before at *;omega

theorem witness {q ℓ : ℕ} (inputs : Fin q → CBCInput n ℓ)
    (g : BitString n → BitString n) : ∀ m : ℕ, ∀ u ∈ cbcNodeSet inputs, ∀ v ∈ cbcNodeSet inputs,
      u ≠ v → cbcRevLastInput g u = cbcRevLastInput g v → u.length ≤ m → v.length ≤ m →
      ∃ u ∈ cbcNodeSet inputs, ∃ v ∈ cbcNodeSet inputs, before u v ∧ cbcNodeCollisionEvent g u v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  have core : ∀ u ∈ cbcNodeSet inputs, ∀ v ∈ cbcNodeSet inputs,
      u ≠ v → cbcRevLastInput g u = cbcRevLastInput g v →
      before u v → v.length ≤ m →
      ∃ u ∈ cbcNodeSet inputs, ∃ v ∈ cbcNodeSet inputs, before u v ∧ cbcNodeCollisionEvent g u v := by
    intro u hu v hv huv hc order hvm
    have hle : u.length ≤ v.length := by rcases order with lt|⟨eq,_⟩ <;> omega
    have hune := ((mem_cbcNodeSet _ _).1 hu).1
    rcases v with _ | ⟨b, p⟩
    · exact absurd rfl ((mem_cbcNodeSet _ _).1 hv).1
    by_cases hp : p = []
    · subst hp
      rcases u with _ | ⟨c, _ | ⟨d, r⟩⟩
      · exact absurd rfl hune
      · rw [cbcRevLastInput_singleton, cbcRevLastInput_singleton] at hc
        subst hc; exact absurd rfl huv
      · simp at hle
    have hpN : p ∈ cbcNodeSet inputs := cbcNodeSet_suffix hv (List.suffix_cons b p) hp
    by_cases hF : cbcNodeFresh g u p
    · exact ⟨u, hu, b :: p, hv, order, by simpa using hp, by simpa using hF, hc⟩
    · have hsmall : ∃ a ∈ cbcNodeSet inputs, a ≠ p ∧
          cbcRevLastInput g a = cbcRevLastInput g p ∧ a.length < (b :: p).length := by
        unfold cbcNodeFresh at hF
        rcases not_and_or.1 hF with h | h
        · push Not at h
          obtain ⟨a, ha, hne, he⟩ := h
          have haN : a ∈ cbcNodeSet inputs :=
            cbcNodeSet_suffix hu (ha.trans (List.tail_suffix u)) hne
          have hal : a.length < u.length := by
            have := ha.length_le; rw [List.length_tail] at this
            have : 0 < u.length := List.length_pos_iff.2 hune
            omega
          refine ⟨a, haN, ?_, he, by omega⟩
          rintro rfl
          have hlen : a.length = u.tail.length := by
            rw [List.length_tail]; simp at hle; omega
          have hut := ha.eq_of_length hlen
          rcases u with _ | ⟨c, u'⟩
          · exact hune rfl
          · simp only [List.tail_cons] at hut; subst hut
            have : c = b := add_left_cancel hc
            subst this; exact huv rfl
        · push Not at h
          obtain ⟨a, ha, hne, he⟩ := h
          have haN : a ∈ cbcNodeSet inputs :=
            cbcNodeSet_suffix hpN (ha.trans (List.tail_suffix p)) hne
          have hal : a.length < p.length := by
            have := ha.length_le; rw [List.length_tail] at this
            have : 0 < p.length := List.length_pos_iff.2 hp
            omega
          exact ⟨a, haN, by rintro rfl; omega, he, Nat.lt_succ_of_lt hal⟩
      obtain ⟨a, haN, hap, he, hal⟩ := hsmall
      have hm : (b :: p).length - 1 < m := by simp at hvm ⊢; omega
      exact IH _ hm a haN p hpN hap he (by simp at hal ⊢; omega) (by simp)
  intro u hu v hv huv hc hum hvm
  rcases orientation huv with h | h
  · exact core u hu v hv huv hc h hvm
  · exact core v hv u hu (Ne.symm huv) hc.symm h hum

end Foundations.CBCOrderedWitness
