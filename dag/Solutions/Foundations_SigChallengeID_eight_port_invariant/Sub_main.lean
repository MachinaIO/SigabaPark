import Definitions.Def_Foundations_SigChallengeIDHostInvariant

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDHostState
open SigChallengeIDSessionClock (slots)
open SigChallengeIDFirstWitnessTape (savedWord)
open SigChallengeIDFinishPrimitive (entry)
open SigChallengeIDHostInvariant

theorem solution {U : Type} (O : Fin 2 × W → StateT U PMF W) (weak : Bool) (pw : W) (n L T j : ℕ)
    (i : Fin 8) (q : W) (s : State) (u : U) (hq : q.length≤T) (hs : Inv T n (j+1) s) :
    ∀ r∈(SigChallengeIDHostDriver.ports (setup weak) (input pw) (session O weak n L) finish (i,q) (s,u)).support,
      Inv T n j r.2.1 ∧ r.1.length≤outputCap pw T n L := by
  exact SigChallengeIDHostInvariant.all O weak pw n L T j i q s u hq hs
