import Definitions.Def_Foundations_CramerShoup_RedCandidate
import Definitions.Def_Foundations_CramerShoup_Answer

/-! # Testing a candidate against the keyed TCR target on tape

The wrapper retains the committed word and its digest while invoking the
supplied hash machine. It returns the candidate exactly when it is distinct
and both digests agree.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
variable (C : CramerShoup.Comp)

def collisionHash : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 7 (pwH C)).seq <|
  (Move.write 8 7 (by decide)).seq <|
  (Move.write 8 3 (by decide)).seq <|
  (Move.copy 7 6).seq <|
  (Move.write 8 7 (by decide)).seq <|
  (Move.write 1 8 (by decide)).seq <|
  (Move.write 1 4 (by decide)).seq <|
  (Move.write 1 5 (by decide)).seq <|
  (Move.write 1 6 (by decide))

def collisionCompare : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.equal 3 5 7).seq <|
  (Move.equal 4 6 8).seq <|
  Move.choose 7 (Move.choose 8 (Move.clear 1) (Move.copy 1 6)) (Move.clear 1)

noncomputable def collisionM := ((collisionHash C).machine C).andThenLin <|
  (normCall C (C.hH.machine TCRHash.Alg.hash)).andThenLin ((collisionCompare C).machine C)

theorem bounded_collisionM : Bounded (fun C _ => collisionM C) := by
  apply Bounded.seq (bounded_route collisionHash ?_)
    (Bounded.seq (bounded_normCall _ (fun C t => (component_costs C t).1)) (bounded_route collisionCompare ?_))
  all_goals intro C; simp only [collisionHash,collisionCompare,Move.seq,Move.read,Move.literal,Move.write,
      Move.copy,Move.equal,Move.choose,Move.clear,Route.seq,Route.read,Route.literal,Route.write,Route.copy,Route.clear]; decide

theorem run_collisionM (s target dig m : List Bool) (hs : s.length = C.pH.keyLen)
    (ht : target.length = pairLen C) (hd : dig.length ≤ Th C) (hm : m.length = pairLen C) :
    (collisionM C).run (encodeTuple [s,target,dig,m]) = PMF.pure
      (if CramerShoup.dig C s m = dig ∧ target ≠ m then m else []) := by
  have hsz : (pwH C).length + C.pH.keyLen + C.P.width + Th C + 1 ≤ Sz C := by unfold Sz; omega
  have hraw : ((C.hH.machine TCRHash.Alg.hash).run (encodeTuple [pwH C,s,m])).map StreamCipher.dec1 =
      PMF.pure (CramerShoup.dig C s m) := by
    have h := CramerShoup.hash_eq_dig C s m
    simp only [TCRHash.hash,out1,Impl.run,PMF.map_comp] at h
    exact h
  have hd' : (CramerShoup.dig C s m).length ≤ Th C := by
    apply decoded_length _ (encodeTuple [pwH C,s,m])
    rw [hraw,PMF.support_pure]; rfl
  have hpre : ((collisionHash C).machine C).run (encodeTuple [s,target,dig,m]) =
      PMF.pure (encodeTuple [encodeTuple [pwH C,s,m],target,dig,m]) := by
    rw [Move.run_machine]
    · simp [collisionHash,Move.seq,Move.read,Move.write,Move.literal,Move.copy,inputStore,
        encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc]
    · simp [encodeTuple_cons,encodeTuple_nil,hs,ht,hm,pairLen,nn,Nb]; omega
    · simp [collisionHash,Move.seq,Move.read,Move.write,Move.literal,Move.copy,inputStore,
        encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,Nb,hs,ht,hm,pairLen] <;> omega
  rw [collisionM,Machine.run_andThenLin,hpre,PMF.pure_bind,Machine.run_andThenLin,
    run_normCall _ _ _ [target,dig,m] (by simp [encodeTuple_cons,encodeTuple_nil,hs,ht,hm,pairLen,nn,Nb]; omega)
      (by change Th C ≤ Nb C; unfold Nb; omega),hraw,PMF.pure_map,PMF.pure_bind,Move.run_machine]
  · by_cases h : CramerShoup.dig C s m = dig <;> by_cases h' : target = m <;>
      simp [collisionCompare,Move.seq,Move.read,Move.equal,Move.choose,Move.copy,Move.clear,
        inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,hd_cons,h,h']
  · simp [encodeTuple_cons,encodeTuple_nil,hs,ht,hm,pairLen,nn,Nb]; omega
  · simp [collisionCompare,Move.seq,Move.read,Move.equal,Move.choose,Move.copy,Move.clear,
      inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,hd_cons,ht,hm,pairLen,Nb] <;> omega

end Foundations.CSM
