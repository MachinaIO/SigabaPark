import Definitions.Def_Foundations_RandomMapOrbit
import Mathlib.Dynamics.PeriodicPts.Defs

/-! Two-register cycle detection for one fixed function. Each round advances
one register once and the other twice, and records whether they have met. -/
namespace Foundations.RandomMapDetector
open Function
structure Registers (X : Type) where
  slow : X
  fast : X
  met : Bool
  calls : ℕ

def run {X : Type} [DecidableEq X] (f : X → X) (x : X) : ℕ → Registers X
  | 0 => ⟨x,x,false,0⟩
  | k+1 =>
    let s := run f x k
    let a := f s.slow
    let b := f (f s.fast)
    ⟨a,b,s.met || decide (a=b),s.calls+3⟩

theorem invariant {X : Type} [DecidableEq X] (f : X → X) (x : X) (m : ℕ) :
    let s := run f x m
    s.slow=f^[m] x ∧ s.fast=f^[2*m] x ∧ s.calls=3*m ∧
      (s.met=true ↔ ∃ k,0<k ∧ k≤m ∧ f^[k] x=f^[2*k] x) := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    obtain ⟨a,b,c,e⟩ := ih
    simp only [run,a,b,c,Nat.mul_succ,iterate_succ_apply',Bool.or_eq_true,decide_eq_true_eq]
    simp only [true_and,e]
    constructor
    · rintro (⟨k,pos,le,eq⟩|eq)
      · exact ⟨k,pos,by omega,eq⟩
      · exact ⟨m+1,by omega,le_rfl,by simpa [Nat.mul_succ,iterate_succ_apply'] using eq⟩
    · rintro ⟨k,pos,le,eq⟩
      by_cases h : k≤m
      · exact Or.inl ⟨k,pos,h,eq⟩
      · obtain rfl : k=m+1 := by omega
        exact Or.inr (by simpa [Nat.mul_succ,iterate_succ_apply'] using eq)

private theorem meet {X : Type} (f : X → X) (x : X) (a b : ℕ) (lt : a<b)
    (eq : f^[a] x=f^[b] x) : ∃ k,0<k ∧ k≤b ∧ f^[k] x=f^[2*k] x := by
  let d := b-a
  have pos : 0<d := by dsimp [d];omega
  let k := d*(b/d)
  have hd := Nat.mod_add_div b d
  have hr := Nat.mod_lt b pos
  have ak : a<k := by dsimp [d,k] at *;omega
  have kb : k≤b := by dsimp [k];omega
  have p : IsPeriodicPt f d (f^[a] x) := by
    change f^[d] (f^[a] x)=_
    rw [←iterate_add_apply,show d+a=b by dsimp [d];omega]
    exact eq.symm
  have h := (p.mul_const (b/d)).apply_iterate (k-a)
  rw [←iterate_add_apply,show k-a+a=k by omega] at h
  refine ⟨k,by omega,kb,?_⟩
  rw [two_mul,iterate_add_apply]
  exact h.symm

theorem faithful {X : Type} [DecidableEq X] (p : X × (X → X)) (m : ℕ)
    (miss : (run p.2 p.1 m).met=false) : Injective (RandomMapOrbit.trace m p) := by
  intro i j e
  have bad := (invariant p.2 p.1 m).2.2.2
  have diff (a b : Fin (m+1)) (lt : a.val<b.val) (eq : RandomMapOrbit.trace m p a=RandomMapOrbit.trace m p b) : False := by
    obtain ⟨k,hk,hb,t⟩ := meet p.2 p.1 a b lt eq
    have := bad.mpr ⟨k,hk,by have := b.isLt;omega,t⟩
    simp_all
  by_contra h
  exact (lt_or_gt_of_ne (fun eq => h (Fin.ext eq))).elim (fun l => diff i j l e) (fun l => diff j i l e.symm)

theorem half {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] (m : ℕ)
    (threshold : 2*Fintype.card X≤(m+1)*m) :
    (∀ (p : X × (X → X)),(run p.2 p.1 m).calls=3*m) ∧
    2*Nat.card {p : X × (X → X) // (run p.2 p.1 m).met=false} ≤ Nat.card (X × (X → X)) := by
  refine ⟨fun p => (invariant p.2 p.1 m).2.2.1,?_⟩
  apply (Nat.mul_le_mul_left 2 (Nat.card_le_card_of_injective
    (fun p : {p : X × (X → X) // (run p.2 p.1 m).met=false} =>
      (⟨p.1,faithful p.1 m p.2⟩ : RandomMapOrbit.Good X m))
    (fun _ _ e => Subtype.ext (congrArg (fun v : RandomMapOrbit.Good X m => v.1) e)))).trans
  exact RandomMapOrbit.half m threshold
end Foundations.RandomMapDetector
