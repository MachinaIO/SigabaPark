import Definitions.Def_Foundations_MerkleSlotExperiment

open Foundations Foundations.MerkleSlotExperiment Cslib Cslib.Probability.PMF MerkleSlotExtraction
variable {I K S W C Coins : Type} [DecidableEq I] [Fintype Coins] [Nonempty Coins]

theorem solution (gen : Coins → K × S) (fallback : K × S) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)]
    (serial : K → W) (hinj : Function.Injective serial) (sign : S → I → W → C)
    (verify : K → I → W → C → Prop) (A : Attacker I K W C) :
    ((honestViews gen fallback (Q*d) serial sign A).map (test (good serial verify d Q))) true ≤
      (Q*d : ℕ) * (((uniformOfFintype (Fin (Q*d))).bind fun g =>
        (planted gen fallback g serial sign A).map (fun z => test (win serial verify z) g.val)) true) := by
  exact Foundations.MerkleSlotExperiment.reduction gen fallback d Q hd serial hinj sign verify A
