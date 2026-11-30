import Definitions.Def_Foundations_HashPrediction

open Foundations Foundations.HashPrediction SigabaNeo

theorem solution (p : UHF.DUFParams) [NeZero p.modulus] (I : Impl UHF.sig)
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
