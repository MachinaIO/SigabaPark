import Definitions.Def_Foundations_DHROMLiveGapBits

open Foundations DHROMLiveGapBits
open SigabaNeo Cslib ROM DLog DHSigncryptionROM
open DHROMProgrammingBits (mix avg)
open DHROMChallengeInversion (coordinateAt)
open DHROMLiveHit (rows)
open DHROMAdaptiveIdentityHit (found)
open Foundations.DHROMLiveGapBits

/-- The fully averaged interactive-DH ROM programming gap has an explicit query-guess factor and uniform polynomial machine cost for either decision-arity assumption. -/
theorem Foundations.DHROMLiveGapBits.programmingSecurity (k : ℕ) : ∃ K d : ℕ,∀ (h : ROM.Params) (G : GroupDesc) (e : ℕ → ℕ → Fin k → ℕ)
    (sec slot : ℕ) (A : Machine (k+1)) (pre post : ℕ → ℕ → List Word) (y : ℕ → ℕ → Word),
    (∀ a b,(pre a b).length=slot) →
    (∀ a b,(encodeTuple (pre a b++shared G a b::post a b)).length≤h.maxInput) →
    (∀ B : Machine k,WinBits sec B.cost (prob (challenge G e B) (fun z => z.1=z.2))) →
    let x := fun a b => encodeTuple (pre a b++shared G a b::post a b)
    let before := mix G (words h G e A (fun _ _ => empty))
    let after := mix G (words h G e A (fun a b => install empty (x a b) (y a b)))
    WinBits sec (A.time*(K*(2+h.maxInput+h.outLen+A.cost+A.time+slot)^d)) |(before [true]).toReal-(after [true]).toReal| := by sorry
