import Definitions.Def_Foundations_RSATDF_MachineLemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The restricted image sampler for repeated RSA

Boneh–Shoup Lemma 13.6, Figure 13.2. Each trial raises a uniformly sampled
residue to the public exponent and multiplies it by the unit challenge in a
marked slot. The decryption exponent witnesses bijectivity only in the proof.
The first successful trial has constant mass on the interval of admissible
images. The timeout probability after T trials is the T-th power of the
single-trial rejection mass. -/
namespace Foundations.RSARevealRange
open Cslib.Probability.PMF RSATDF
open scoped ENNReal
variable {n : ℕ} [NeZero n]

def bound (l : ℕ) := 2^(l-1) * 2^(l-1)

theorem widths {l e p q : ℕ} (hl : 0<l) (hpq : (p,q)∈RSA.primePairs l e) :
    bound l < p*q ∧ p*q ≤ 4*bound l := by
  simp only [RSA.primePairs,Finset.mem_filter,Finset.mem_product,RSA.goodPrimes,Finset.mem_Ico] at hpq
  obtain ⟨⟨⟨⟨hp,hP⟩,_⟩,⟨⟨hq,hQ⟩,_⟩⟩,hne⟩ := hpq
  have hpow : 2^l=2^(l-1)*2 := by conv_lhs => rw [show l=l-1+1 by omega,pow_succ]
  have hrep : 2^(l-1)<p ∨ 2^(l-1)<q := by omega
  let b := 2^(l-1)
  have hb : 0<b := by dsimp [b]; positivity
  constructor
  · rcases hrep with h|h
    · exact Nat.mul_lt_mul_of_lt_of_le h hq (lt_of_lt_of_le hb hq)
    · rw [Nat.mul_comm p q]; exact Nat.mul_lt_mul_of_lt_of_le h hp (lt_of_lt_of_le hb hp)
  · rw [hpow] at hP hQ
    exact (Nat.mul_le_mul hP.le hQ.le).trans_eq (by unfold bound; ring)

def interval (b : ℕ) (hb : b<n) : Finset (ZMod n) :=
  Finset.univ.map ⟨fun i : Fin b => ((i.val+1 : ℕ) : ZMod n),by
    intro i j h
    have := congrArg ZMod.val h
    simp only [ZMod.val_natCast_of_lt (show i.val+1<n by omega),
      ZMod.val_natCast_of_lt (show j.val+1<n by omega)] at this
    exact Fin.ext (by omega)⟩

theorem membership (b : ℕ) (hb : b<n) (a : ZMod n) :
    a ∈ interval b hb ↔ 0<a.val ∧ a.val≤b := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    change 0<(((i.val+1:ℕ):ZMod n)).val ∧ (((i.val+1:ℕ):ZMod n)).val≤b
    rw [ZMod.val_natCast_of_lt (by omega)]; omega
  · intro ⟨h₁,h₂⟩
    refine Finset.mem_map.mpr ⟨⟨a.val-1,by omega⟩,Finset.mem_univ _,?_⟩
    change ((a.val-1+1:ℕ):ZMod n)=a
    rw [Nat.sub_add_cancel (by omega),ZMod.natCast_zmod_val]

def image (e : ℕ) (u : (ZMod n)ˣ) (x : ZMod n) := x^e*(u:ZMod n)

theorem permutes {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (hn : n=p*q)
    (hd : e*d%((p-1)*(q-1))=1) (u : (ZMod n)ˣ) : Function.Bijective (image e u) := by
  have hundo (x : ZMod n) : (x^e)^d=x := by
    have h := RSATDF.MachineLemmas.rsa_inv hp hq hne hd (x := x.val) (hn ▸ ZMod.val_lt x)
    rw [← Nat.pow_mod,←hn] at h
    simpa using congrArg (fun z : ℕ => (z : ZMod n)) h
  have hi := (Finite.injective_iff_bijective (f := fun x : ZMod n => x^e)).mp
    (Function.LeftInverse.injective hundo)
  exact (u.mulRight.bijective.comp hi)

noncomputable def trial (e : ℕ) (u : (ZMod n)ˣ) := (uniformOfFintype (ZMod n)).map (image e u)

theorem uniform (e : ℕ) (u : (ZMod n)ˣ) (h : Function.Bijective (image e u)) :
    trial e u = uniformOfFintype (ZMod n) := uniformOfFintype_map_equiv (Equiv.ofBijective _ h)

theorem failure (e b T : ℕ) (u : (ZMod n)ˣ) (hi : Function.Bijective (image e u)) (hb : b<n) :
    (tryLoop (trial e u) (interval b hb) T none).toReal = (1-(b:ℝ)/n)^T := by
  rw [uniform _ _ hi,tryLoop_none,ENNReal.toReal_pow]
  congr 1
  let c := uniformOfFintype (ZMod n)
  have h := card_mul_add_rejMass c (interval b hb) (n:ℝ≥0∞)⁻¹
    (by intro a _; simp [c,uniformOfFintype_apply,ZMod.card])
  have hc : (interval b hb).card=b := by simp [interval]
  rw [hc] at h
  have hfin : rejMass c (interval b hb) ≠ ⊤ := by
    intro ht; simp [ht] at h
  have hpos : 0<n := NeZero.pos _
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (by finiteness) hfin] at h'
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_inv,ENNReal.toReal_one] at h'
  change (rejMass c _).toReal = _
  rw [div_eq_mul_inv]; linarith

theorem expected (e b : ℕ) (u : (ZMod n)ˣ) (hi : Function.Bijective (image e u))
    (hb : b<n) (hq : n≤4*b) :
    (∑' t : ℕ, (tryLoop (trial e u) (interval b hb) t none).toReal) ≤ 4 := by
  simp_rw [failure _ _ _ _ hi hb]
  have hn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have hb' : (b:ℝ)<n := by exact_mod_cast hb
  have hq' : (n:ℝ)≤4*b := by exact_mod_cast hq
  have hr : 0<(b:ℝ)/n := div_pos (by linarith) hn
  rw [tsum_geometric_of_lt_one (by have := (div_lt_one hn).mpr hb'; linarith) (by linarith)]
  rw [sub_sub_cancel,inv_div]
  exact (div_le_iff₀ (by linarith : (0:ℝ)<b)).mpr (by linarith)

end Foundations.RSARevealRange
