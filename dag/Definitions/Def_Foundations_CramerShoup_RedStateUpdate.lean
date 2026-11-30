import Definitions.Def_Foundations_CramerShoup_RedPacked

/-! # Writing answers, challenge ciphertexts and collision witnesses

A successful encryption replaces the sole replay word. A monitored decryption
replaces the collision witness. Each transition returns the ordinary pair
consumed by the local and forwarding routines.
-/
namespace Foundations.CSM.StateUpdate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM
open Packed
variable (C : CramerShoup.Comp)

def changeField (witness : Bool) : Move (nn C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 5 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 5 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 5 (by decide) (by decide) (by decide)).seq <|
  (if witness then Move.copy 6 4 else Move.copy 8 4).seq <|
  (Move.write 9 6 (by decide)).seq <| (Move.write 9 7 (by decide)).seq <|
  (Move.write 9 8 (by decide)).seq <| (Move.takeWord 9 5 (by decide) (nn C) le_rfl).seq <|
  (Move.write 1 3 (by decide)).seq <| Move.write 1 9 (by decide)

def next (witness : Bool) (w v r seed fresh : List Bool) :=
  if witness then state fresh v r seed else state w v fresh seed

theorem run (witness : Bool) (a fresh w v r seed : List Bool)
    (ha : a.length < nn C) (hf : fresh.length < nn C) (hs : (state w v r seed).length < nn C)
    (hn : (next witness w v r seed fresh).length ≤ nn C)
    (hi : (encodeTuple [a,fresh,state w v r seed]).length ≤ 4*nn C+4) :
    (wide C (changeField C witness)).run (encodeTuple [a,fresh,state w v r seed]) =
      PMF.pure (encodeTuple [a,next witness w v r seed fresh]) := by
  have sizes := hs
  simp [state,encodeTuple_cons,encodeTuple_nil] at sizes
  have hw : w.length < nn C := by omega
  have hv : v.length < nn C := by omega
  have hr : r.length < nn C := by omega
  have hseed : seed.length ≤ nn C := by omega
  rw [wide_run _ _ _ hi]
  · cases witness <;> simp (config := {maxSteps := 600000}) [changeField,next,state,Move.seq,Move.copy,
      Move.read,Move.write,Move.takeWord,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,
      List.append_assoc,inputStore,List.take_of_length_le hseed]
  · cases witness <;> simp [next,state,encodeTuple_cons,encodeTuple_nil] at hn hs
    all_goals
      simp (config := {maxSteps := 600000}) [changeField,state,Move.seq,Move.copy,Move.read,Move.write,Move.takeWord,
        encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,inputStore,
        List.take_of_length_le hseed] <;> omega

theorem bounded (witness : Bool) : Bounded (fun C _ => wide C (changeField C witness)) := by
  refine ⟨KMX,4,fun C t => wide_cost C _ t ?_⟩
  cases witness <;> simp only [changeField,Move.seq,Move.read,Move.copy,Move.write,Move.takeWord,Route.seq,
    Route.read,Route.copy,Route.write,Bool.false_eq_true,ite_true,ite_false] <;> decide

end Foundations.CSM.StateUpdate
