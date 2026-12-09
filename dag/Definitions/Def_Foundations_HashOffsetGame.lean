import Definitions.Def_Foundations_HashOffsetTape

/-! # The prediction experiment with a compiled mask and a shared n-bit key
The hash machine runs on both messages. The two masking machines receive the same
uniform word. The observed and guessed tags are canonical residues modulo 2^n. -/
namespace Foundations.HashOffsetGame
open SigabaNeo SigabaNeo.Lattices.Algo Cslib HashOffsetTape
abbrev params (k : ℕ) (lens : Finset ℕ) (n : ℕ) (eps : ℚ) : UHF.DUFParams :=
  ⟨k,lens,2^n,eps⟩

noncomputable def game (k n : ℕ) (lens : Finset ℕ) (eps : ℚ) (I : Impl UHF.sig)
    (m : HashPrediction.Msg lens) (f : ZMod (2^n) → HashPrediction.Msg lens × ZMod (2^n)) : PMF Bool :=
  let N := n+(I.machine UHF.Alg.hash).time
  let H := UHF.hash I (UHF.dufParamsWord (params k lens n eps))
  (uniformWord k).bind fun key => (H key m.val).bind fun u =>
    (uniformWord n).bind fun y => (applyMask n N u y).bind fun t =>
      (H key (f t).1.val).bind fun v =>
        (applyMask n N v y).map fun z => decide ((f t).1.val ≠ m.val ∧ z = (f t).2)

theorem length_hash (I : Impl UHF.sig) (a k m v : W) (hv : v ∈ (UHF.hash I a k m).support) :
    v.length ≤ (I.machine UHF.Alg.hash).time := by
  rw [UHF.hash,Glue.out1_eq_map _ _ rfl,PMF.support_map] at hv
  obtain ⟨w,hw,rfl⟩ := hv
  exact (ElGamalM.length_dec1_le _).trans (ElGamalM.length_le_time_of_mem _ _ _ hw)

theorem exact_law (k n : ℕ) (lens : Finset ℕ) (eps : ℚ) (I : Impl UHF.sig)
    (m : HashPrediction.Msg lens) (f : ZMod (2^n) → HashPrediction.Msg lens × ZMod (2^n)) :
    game k n lens eps I m f = HashPrediction.masked (params k lens n eps) I m f := by
  unfold game HashPrediction.masked
  apply Probability.PMF.bind_congr_on_support
  intro key _
  apply Probability.PMF.bind_congr_on_support
  intro u hu
  change _ = (Probability.PMF.uniformOfFintype (ZMod (2^n))).bind _
  rw [← uniform_residue n, PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  have ly := BitString.length_of_mem_support_uniformList hy
  have lu := length_hash _ _ _ _ _ hu
  rw [apply_law _ _ _ _ (by omega) (by omega),PMF.pure_bind]
  simp only [params,CarterWegman.digest_eq_dec,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro v hv
  have lv := length_hash _ _ _ _ _ hv
  rw [apply_law _ _ _ _ (by omega) (by omega),PMF.pure_bind]
  rfl

open HashPrediction

theorem residue_bound (p : UHF.DUFParams) [NeZero p.modulus] (I : Impl UHF.sig)
    (h : UHF.EpsDUF p I) (he : 0 ≤ p.eps) (m : Msg p.msgLens)
    (f : ZMod p.modulus → Msg p.msgLens × ZMod p.modulus) :
    prob (masked p I m f) (· = true) ≤ (p.eps : ℝ) := by
  classical
  let U := Cslib.Probability.PMF.uniformOfFintype (ZMod p.modulus)
  let H := UHF.hash I (UHF.dufParamsWord p)
  let G := fun (k u : Word) (t : ZMod p.modulus) =>
    (H k (f t).1.val).map fun v => decide ((f t).1.val ≠ m.val ∧
      UHF.digest p.modulus v - UHF.digest p.modulus u = (f t).2 - t)
  have rotate (k u : Word) :
      (U.bind fun pad =>
        let t := UHF.digest p.modulus u + pad
        (H k (f t).1.val).map fun v =>
          decide ((f t).1.val ≠ m.val ∧ UHF.digest p.modulus v + pad = (f t).2))
      = U.bind (G k u) := by
    let e := Equiv.addLeft (UHF.digest p.modulus u)
    calc
      _ = (U.map e).bind (G k u) := by
        rw [PMF.bind_map]
        apply congrArg (PMF.bind U)
        funext pad
        apply congrArg (fun g => (H k (f (UHF.digest p.modulus u + pad)).1.val).map g)
        funext v
        simp only [e, Equiv.coe_addLeft]
        congr 1
        apply propext
        constructor <;> rintro ⟨hn, hz⟩ <;> exact ⟨hn, by linear_combination hz⟩
      _ = _ := by rw [show U.map e = U from Cslib.Probability.PMF.uniformOfFintype_map_equiv e]
  have law : masked p I m f = U.bind (fun t =>
      (uniformWord p.keyLen).bind fun k => (H k m.val).bind fun u => G k u t) := by
    unfold masked
    change ((uniformWord p.keyLen).bind fun k => (H k m.val).bind fun u => _) = _
    rw [PMF.bind_comm U (uniformWord p.keyLen)]
    apply congrArg (PMF.bind _)
    funext k
    rw [PMF.bind_comm U (H k m.val)]
    apply congrArg (PMF.bind _)
    funext u
    exact rotate k u
  rw [law]
  apply mix_le _ _ _ (by exact_mod_cast he)
  intro t
  by_cases hn : (f t).1.val = m.val
  · simp [G, hn, CarterWegman.prob_true]
    exact_mod_cast he
  · simpa [G, H, hn, UHF.differenceLaw] using
      h m.val (f t).1.val m.property (f t).1.property (Ne.symm hn) ((f t).2 - t)

end Foundations.HashOffsetGame
