import Definitions.Def_Foundations_MerkleSlotExtraction

open Foundations Foundations.MerkleSlotExtraction Cslib Cslib.Probability.PMF IndexedSignatureTree
variable {I K W C : Type} [DecidableEq I]

theorem Foundations.MerkleSlotExtraction.indexed_guess_bound (serial : K → W) (hinj : Function.Injective serial) (verify : K → I → W → C → Prop)
    (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)] (views : PMF (View I K W C)) :
    (views.map (test (good serial verify d Q))) true ≤
      (Q*d : ℕ) * (((uniformOfFintype (Fin (Q*d))).bind fun g =>
        views.map (fun z => test (win serial verify z) g.val)) true) := by
  sorry
