import Definitions.Def_Foundations_ROMReachableReplay

open Foundations Foundations.ROMReachableReplay
open SigabaNeo Cslib Turing MultiTapeMachine ROM
variable {ops : ℕ} {Z S T Y : Type}

theorem solution (A : Machine ops) (x : Word) (P : Host ops S) (Q : Host ops T)
    (s : Z → S) (t : Z → T) (Inv : ℕ → Z → Prop) (K : ℕ) (law : Coupling K P Q s t Inv)
    (f : Word → S → PMF Y) (g : Word → T → PMF Y)
    (done : ∀ n z w, Inv n z → w.length≤K → f w (s z)=g w (t z))
    (z : Z) (start : Inv A.time z) (clock : A.time≤K) :
    ((A.runWith P x (s z)).bind (fun r => f r.1 r.2)) =
    ((A.runWith Q x (t z)).bind (fun r => g r.1 r.2)) := by
  exact Foundations.ROMReachableReplay.session A x P Q s t Inv K law f g done z start clock
