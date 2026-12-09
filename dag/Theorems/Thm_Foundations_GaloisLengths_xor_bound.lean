import Definitions.Def_Foundations_GaloisLengths

open SigabaNeo Foundations Foundations.GaloisLengths Cslib.Probability.PMF

theorem Foundations.GaloisLengths.xor_bound {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (block : Block ↪ F) (tag : (Length × Length) ↪ F) (card : Fintype.card F = 2^128)
    (x y : Input) (hne : x ≠ y) (δ : F) :
    prob (uniformOfFintype F) (fun k => digest block tag k x + digest block tag k y = δ) ≤
      ((max (blocks x) (blocks y)+1 : ℕ) : ℝ) / 2^128 := by
  sorry
