import Definitions.Def_Foundations_ThresholdGSValidation

/-! Theorem 22.11. From differing unblamed decryptions, scan the two
submitted lists for a verified share different from the known honest
share. The resulting proof certifies a false DH statement. -/
namespace Foundations.ThresholdGSSoundness
open Foundations.ThresholdGSValidation Foundations.ThresholdElGamalFull
open Cslib.Crypto.Protocols.SecretSharing
variable {q N : ℕ} [Fact q.Prime] {G M P : Type} [CommGroup G] [DecidableEq G]

def wrong (verify : G → G → G → P → Bool) (g v : G) (s : ZMod q) : Report G P → Bool
  | none => false
  | some (y,π) => verify (power g s) v y π && decide (y ≠ power v s)

def select (verify : G → G → G → P → Bool) (g v : G) (s : Fin N → ZMod q)
    (J : Finset (Fin N)) (w : J → Report G P) : Option (G × G × P) :=
  let B := (Finset.univ : Finset J).filter fun (i : J) => wrong verify g v (s i) (w i)
  if h : B.Nonempty then
    let i := B.min' h
    (w i).map (fun z => (power g (s i),z))
  else none

def falseProof (verify : G → G → G → P → Bool) (g v : G) : Option (G × G × P) → Prop
  | none => False
  | some (u,y,π) => verify u v y π=true ∧ ¬dh (q := q) g u v y

theorem select_spec (verify : G → G → G → P → Bool) (g v : G) (hg : Function.Injective (power (q := q) g))
    (s : Fin N → ZMod q) (J : Finset (Fin N)) (w : J → Report G P) :
    (select verify g v s J w = none ↔ ∀ i : J, wrong verify g v (s i) (w i)=false) ∧
    (select verify g v s J w ≠ none → falseProof (q := q) verify g v (select verify g v s J w)) := by
  unfold select
  dsimp only
  split
  · rename_i h
    let i : J := Finset.min' _ h
    have hi := Finset.min'_mem _ h
    have hb : wrong verify g v (s i) (w i)=true := (Finset.mem_filter.mp hi).2
    cases hw : w i with
    | none => simp [hw,wrong] at hb
    | some z =>
      obtain ⟨y,π⟩ := z
      have hh := hb
      simp only [hw,wrong,Bool.and_eq_true,decide_eq_true_eq] at hh
      simp only [Option.map_some,reduceCtorEq,false_iff,ne_eq,not_false_eq_true,true_implies,falseProof]
      exact ⟨fun all => by simpa [all i] using hb,hh.1,fun hd => hh.2 ((true_share g v hg _ _).mp hd)⟩
  · rename_i h
    constructor
    · refine ⟨fun _ i => ?_,fun _ => rfl⟩
      cases he : wrong verify g v (s i) (w i) with
      | false => rfl
      | true => exact (h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩).elim
    · simp

structure Attempt (G M P : Type) (J K : Finset (Fin N)) where
  ctOK : Bool
  base : G
  left : J → Report G P
  right : K → Report G P

variable (p : Shamir.Params (ZMod q) (Fin N)) (a : ZMod q) (r : Shamir.Randomness p)
variable (verify : G → G → G → P → Bool) (g : G) (dec : G → M)
variable {J K : Finset (Fin N)}

def inconsistent (t : Attempt G M P J K) :=
  let u := fun i => power g (Shamir.share p r a i)
  ∃ m m', ThresholdGSValidation.combine p verify t.ctOK u t.base dec J t.left = .inr m ∧
    ThresholdGSValidation.combine p verify t.ctOK u t.base dec K t.right = .inr m' ∧ m≠m'

noncomputable def extract (t : Attempt G M P J K) :=
  let s := Shamir.share p r a
  (select verify g t.base s J t.left).orElse (fun _ => select verify g t.base s K t.right)

theorem extract_correct (hg : Function.Injective (power (q := q) g)) (order : ∀ v : G, v^q=1)
    (hj : p.threshold<J.card) (hk : p.threshold<K.card) (t : Attempt G M P J K) :
    inconsistent p a r verify g dec t → falseProof (q := q) verify g t.base (extract p a r verify g t) := by
  rintro ⟨m,m',hm,hm',hne⟩
  let s := Shamir.share p r a
  have hl := select_spec verify g t.base hg s J t.left
  have hr := select_spec verify g t.base hg s K t.right
  change falseProof (q := q) verify g t.base ((select verify g t.base s J t.left).orElse _)
  cases h : select verify g t.base s J t.left with
  | some z => simpa [h] using hl.2 (by simp [h])
  | none =>
    apply hr.2
    intro h'
    have wl := hl.1.mp h
    have wr := hr.1.mp h'
    rcases inconsistency_witness p verify t.ctOK g t.base (order _) a r dec J K hj hk t.left t.right m m' hm hm' hne with
      ⟨j,y,π,hw,hv,hy⟩ | ⟨j,y,π,hw,hv,hy⟩
    · simpa [s,hw,wrong,hv,hy] using wl j
    · simpa [s,hw,wrong,hv,hy] using wr j

/-- Complete trial data, allowing the two coalitions and ciphertext-dependent
symmetric decryption to be chosen after the adversary receives all key shares. -/
structure Trial (p : Shamir.Params (ZMod q) (Fin N)) (G M P : Type) where
  secret : ZMod q
  coins : Shamir.Randomness p
  leftSet : Finset (Fin N)
  rightSet : Finset (Fin N)
  qualifiedLeft : p.threshold<leftSet.card
  qualifiedRight : p.threshold<rightSet.card
  decrypt : G → M
  attempt : Attempt G M P leftSet rightSet

theorem soundness_bound (hg : Function.Injective (power (q := q) g)) (order : ∀ v : G, v^q=1)
    (μ : PMF (Trial p G M P)) :
    μ.toOuterMeasure {t | inconsistent p t.secret t.coins verify g t.decrypt t.attempt} ≤
      μ.toOuterMeasure {t | falseProof (q := q) verify g t.attempt.base
        (extract p t.secret t.coins verify g t.attempt)} := by
  apply μ.toOuterMeasure.mono
  exact fun t => extract_correct p t.secret t.coins verify g t.decrypt hg order t.qualifiedLeft t.qualifiedRight t.attempt

/-- The ideal DDH membership test of §22.3.3. A unit proof carries no data. -/
noncomputable def ddhCheck (g u v y : G) (_ : Unit) : Bool :=
  open scoped Classical in decide (dh (q := q) g u v y)

theorem ddh_zero (hg : Function.Injective (power (q := q) g)) (order : ∀ v : G, v^q=1)
    (μ : PMF (Trial p G M Unit)) :
    μ.toOuterMeasure {t | inconsistent p t.secret t.coins (ddhCheck (q := q) g) g t.decrypt t.attempt}=0 := by
  classical
  apply le_antisymm _ bot_le
  refine (soundness_bound p _ g hg order μ).trans ?_
  have hn (t : Trial p G M Unit) :
      ¬falseProof (q := q) (ddhCheck (q := q) g) g t.attempt.base
        (extract p t.secret t.coins (ddhCheck (q := q) g) g t.attempt) := by
    cases extract p t.secret t.coins (ddhCheck (q := q) g) g t.attempt with
    | none => exact id
    | some z => simp [falseProof,ddhCheck]
  simp [hn]

end Foundations.ThresholdGSSoundness
