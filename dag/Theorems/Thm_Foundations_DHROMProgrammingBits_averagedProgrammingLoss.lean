import Definitions.Def_Foundations_DHROMProgrammingBits

open Foundations DHROMProgrammingBits
open SigabaNeo Cslib ROM DLog DHSigncryptionROM DHROMChallengeInversion
open scoped ENNReal

/-- Under either interactive DH assumption, reprogramming the ROM at the DH coordinate changes output-one probability by at most the uniform inverter budget times the public-query factor divided by two to the security bits. -/
theorem Foundations.DHROMProgrammingBits.averagedProgrammingLoss : ∃ K d : ℕ,∀ (h : ROM.Params) (G : GroupDesc) (sec : ℕ) (A : Machine 1)
    (pre post : ℕ → ℕ → List Word) (y : ℕ → ℕ → Word) (slot : ℕ),
    (∀ a b,(pre a b).length=slot) →
    (∀ a b,(encodeTuple (pre a b++shared G a b::post a b)).length≤h.maxInput) →
    ICDH G sec ∨ I2CDH G sec →
    let x := fun a b => encodeTuple (pre a b++shared G a b::post a b)
    let before := mix G (words h G A (fun _ _ => empty))
    let after := mix G (words h G A (fun a b => program (record false empty (x a b)) (x a b) (y a b)))
    WinBits sec (A.time*(K*(1+h.maxInput+h.outLen+A.cost+slot)^d))
      |(before [true]).toReal-(after [true]).toReal| := by sorry
