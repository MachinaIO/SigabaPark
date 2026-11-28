import Definitions.Def_SquareZeroSelfKey
import Mathlib.Tactic

open Polynomial SquareZeroSelfKey
variable {R : Type} [CommRing R]

theorem SquareZeroSelfKey.bankLaw {I : Type} (a s : R) (g e : I → R) (f : I → R[X]) (top : I → Bool)
    (hz : (s-a)^2=0) (view : I → R × R) (L K : I → R) :
    (Nat.card {H : I → R // (fun i ↦ transformed s a (H i) (e i) (target (g i) (f i) (top i))) = view} =
      Nat.card {A : I → R // (fun i ↦ native s ((f i).eval s) (g i) (e i) (A i) (top i)) = view}) ∧
    (∃ perm : (I → R × R) ≃ (I → R × R), ∀ x i,
      perm x i = ((x i).1-L i,(x i).2+a*(x i).1+K i)) ∧
    (∀ (t A J E k U d p : R), d*p=0 →
      a*(A+p*J)+d*(t*A+E+p*k)+U=(a+d*t)*(A+p*J)+(d*E+U)) ∧
    (∀ (u d p k : R), d=p*k → d*p=0 → (d*u)^2=0) ∧
    (∀ (E U : Int), -1≤E ∧ E≤1 → -(2^18)≤U ∧ U<2^18 →
      -786432 ≤ (2^19)*E+U ∧ (2^19)*E+U ≤ 786431) ∧
    (∀ z : ZMod (2^38), Fintype.card {x : ZMod (2^38) // binaryDecode (x+z)=false}=2^37) := by sorry
