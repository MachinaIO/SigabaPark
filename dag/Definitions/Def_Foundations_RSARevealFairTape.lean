import Definitions.Def_Foundations_RSARevealTableLaw
import Definitions.Def_Foundations_MerkleLeafCoins

/-! # Finite fair-coin source for the interactive RSA blinding table
Each candidate uses the full public modulus width. Values outside the modulus
are rejected together with inadmissible RSA images. One quarter of the bit
patterns succeed at the standard RSA widths, for either mask value. -/
namespace Foundations.RSARevealFairTape
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Cslib.Probability.PMF RSATDF RSARevealRange
open RSA (uniformBelow)
open scoped ENNReal
variable {n : ℕ} [NeZero n]

noncomputable def accepted (e b : ℕ) (hb : b<n) (u : (ZMod n)ˣ) :=
  (RSARevealSampling.eligible e u (interval b hb)).map ⟨ZMod.val,ZMod.val_injective n⟩

theorem cardinal (e b : ℕ) (hb : b<n) (u : (ZMod n)ˣ) (perm : Function.Bijective (image e u)) :
    (accepted e b hb u).card=b := by
  classical
  let F:=Equiv.ofBijective (image e u) perm
  have eq : RSARevealSampling.eligible e u (interval b hb)=(interval b hb).map F.symm.toEmbedding := by
    ext x;simp only [RSARevealSampling.eligible,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro h;exact ⟨F x,h,F.symm_apply_apply x⟩
    · rintro ⟨v,h,rfl⟩;change F (F.symm v)∈_;simpa using h
  rw [accepted,Finset.card_map,eq,Finset.card_map];simp [interval]

theorem legal (e b : ℕ) (hb : b<n) (u : (ZMod n)ˣ) (a : ℕ) :
    a∈accepted e b hb u ↔ a<n ∧ 0<(image e u (a : ZMod n)).val ∧ (image e u (a : ZMod n)).val≤b := by
  constructor
  · rintro h
    obtain ⟨x,mem,rfl⟩:=Finset.mem_map.mp h
    have v:= (Finset.mem_filter.mp mem).2
    change x.val<n ∧ 0<(image e u (x.val : ZMod n)).val ∧ (image e u (x.val : ZMod n)).val≤b
    simpa only [ZMod.natCast_zmod_val] using And.intro x.val_lt ((membership b hb (image e u x)).mp v)
  · rintro ⟨ha,h⟩
    apply Finset.mem_map.mpr
    refine ⟨(a : ZMod n),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(membership ..).mpr h⟩,?_⟩
    exact ZMod.val_natCast_of_lt ha

noncomputable def draw (w e b T : ℕ) (hb : b<n) (u : (ZMod n)ˣ) :=
  ((RevocationTree.Setup.bits (w*T)).run []).map (MachineLemmas.firstGood w val (accepted e b hb u) T)

theorem law (w e b T : ℕ) (hb : b<n) (u : (ZMod n)ˣ) : draw w e b T hb u =
    tryLoop (uniformBelow (2^w)) (accepted e b hb u) T := by
  rw [draw,RevocationTree.Setup.bits_run,MachineLemmas.map_firstGood,MachineLemmas.uniformBelow_two_pow]

theorem timeout (w e b T : ℕ) (hb : b<n) (hn : n≤2^w) (u : (ZMod n)ˣ)
    (perm : Function.Bijective (image e u)) :
    (draw w e b T hb u none).toReal=(1-(b:ℝ)/(2:ℝ)^w)^T := by
  rw [law,tryLoop_none,ENNReal.toReal_pow];congr 1
  let cand:=uniformBelow (2^w)
  have mass:=card_mul_add_rejMass cand (accepted e b hb u) ((2^w:ℕ):ℝ≥0∞)⁻¹
    (fun a ha => uniformBelow_apply_of_lt (((legal _ _ _ _ _).mp ha).1.trans_le hn))
  rw [cardinal _ _ _ _ perm] at mass
  have fin : rejMass cand (accepted e b hb u)≠⊤ := by intro h;simp [h] at mass
  have eq:=congrArg ENNReal.toReal mass
  rw [ENNReal.toReal_add (by finiteness) fin] at eq
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_inv,ENNReal.toReal_one,Nat.cast_pow,Nat.cast_ofNat,ENNReal.toReal_pow,ENNReal.toReal_ofNat] at eq
  change (rejMass cand _).toReal=_
  rw [div_eq_mul_inv];linarith

theorem rsaClock (l e T : ℕ) (hl : 0<l) (hb : bound l<n) (hn : n≤4*bound l) (u : (ZMod n)ˣ)
    (perm : Function.Bijective (image e u)) :
    (draw (2*l) e (bound l) T hb u none).toReal=(3/4:ℝ)^T := by
  have width : 2^(2*l)=4*bound l := by
    have exp : 2*l=(l-1)+(l-1)+2 := by omega
    rw [exp,pow_add,pow_add];unfold bound;ring
  rw [timeout _ _ _ _ _ (width ▸ hn) _ perm]
  congr 1
  have w : (2:ℝ)^(2*l)=4*(bound l:ℝ) := by exact_mod_cast width
  rw [w];have p : 0<(bound l:ℝ) := by unfold bound;positivity
  field_simp;ring
end Foundations.RSARevealFairTape
