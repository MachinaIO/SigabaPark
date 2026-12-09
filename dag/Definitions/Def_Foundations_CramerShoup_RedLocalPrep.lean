import Definitions.Def_Foundations_CramerShoup_RedLocalSelect
import Definitions.Def_Foundations_CramerShoup_Clip

/-! # Preparing the local decryption predicates

The input holds the line exponent, the retained secret key, the committed pair
and digest, and the bounded ciphertext query. The stage extracts the two
candidate group words and prepares the real and rejecting decryption inputs.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
variable (C : CramerShoup.Comp)

def collisionArg (s target dig x : List Bool) := encodeTuple [s,target,dig,padPair C x]

def localSaved (r : CramerShoup.Rest) (target dig x : List Bool) :=
  [collisionArg C r.s target dig x,decInput C r x,decInput C r []]

def localFields : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 10 7).seq <|
  (Move.softRead 8 10 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 9 10 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 11 7).seq <|
  (Move.takeWord 14 11 (by decide) (pairLen C) (by have := width_le_Sz C; unfold pairLen Nb; omega)).seq <|
  (Move.literal 15 (List.replicate (pairLen C) false)).seq <|
  (Move.takeWord 14 15 (by decide) (pairLen C) (by have := width_le_Sz C; unfold pairLen Nb; omega)).seq <|
  (Move.takeWord 16 14 (by decide) (pairLen C) (by have := width_le_Sz C; unfold pairLen Nb; omega)).seq <|
  (Move.copy 12 4).seq <|
  (Move.read 13 12 (by decide) (by decide) (by decide)).seq <|
  (Move.write 17 13 (by decide)).seq <|
  (Move.write 17 5 (by decide)).seq <|
  (Move.write 17 6 (by decide)).seq <|
  (Move.write 17 16 (by decide)).seq <|
  (Move.literal 20 (pwE C)).seq <|
  (Move.write 18 20 (by decide)).seq <|
  (Move.copy 20 4).seq <|
  (Move.write 18 20 (by decide)).seq <|
  (Move.copy 19 18).seq <|
  (Move.write 19 20 (by decide)).seq <|
  (Move.write 18 7 (by decide)).seq <|
  (Move.write 1 9 (by decide)).seq <|
  (Move.write 1 8 (by decide)).seq <|
  (Move.write 1 3 (by decide)).seq <|
  (Move.write 1 17 (by decide)).seq <|
  (Move.write 1 18 (by decide)).seq <|
  (Move.write 1 19 (by decide))

theorem bounded_localFields : Bounded (fun C _ => (localFields C).machine C) := by
  apply bounded_route; intro C
  simp only [localFields,Move.seq,Move.read,Move.softRead,Move.takeWord,Move.literal,Move.copy,Move.write,
    Route.seq,Route.read,Route.literal,Route.copy,Route.write]; decide

theorem localSaved_bounds (r : CramerShoup.Rest) (target dig x : List Bool)
    (hs : r.s.length = C.pH.keyLen) (ht : target.length = pairLen C) (hd : dig.length ≤ Th C)
    (hx : x.length ≤ ciphertextBound C+1) :
    ∀ y ∈ localSaved C r target dig x, y.length < Nb C := by
  have sz : C.pH.keyLen + C.P.width + C.ctLen + Th C + (pwE C).length + 1 ≤ Sz C := by unfold Sz; omega
  intro y hy; simp [localSaved] at hy
  rcases hy with rfl|rfl|rfl
  all_goals simp only [collisionArg,decInput,st,encodeTuple_cons,encodeTuple_nil,length_frame,
    List.length_append,List.length_nil,padPair_length,ht,hs,pairLen,ex,length_toBits,W,DHM.DHImpl.W,Nb]
  all_goals unfold ciphertextBound at hx; omega

theorem run_localFields (r : CramerShoup.Rest) (α : ℕ) (target dig x : List Bool)
    (hs : r.s.length = C.pH.keyLen) (ht : target.length = pairLen C) (hd : dig.length ≤ Th C)
    (hx : x.length ≤ ciphertextBound C+1) :
    ((localFields C).machine C).run (encodeTuple [ex C α,st C r,target,dig,x]) =
    PMF.pure (encodeTuple (rawW C x::rawV C x::ex C α::localSaved C r target dig x)) := by
  have sz : C.pH.keyLen + C.P.width + C.ctLen + Th C + (pwE C).length + 1 ≤ Sz C := by unfold Sz; omega
  have hh := raw_lengths C x
  have hh1 := hh.1
  have hh2 := hh.2.1
  have hp := padPair_length C x
  rw [Move.run_machine]
  · simp [localFields,Move.seq,Move.read,Move.softRead,Move.takeWord,Move.literal,Move.copy,Move.write,
      inputStore,localSaved,collisionArg,padPair,decInput,st,rawV,rawW,encodeTuple_cons,encodeTuple_nil,peel_frame,
      peel_single,List.append_assoc]
  · simp [st,encodeTuple_cons,encodeTuple_nil,ex,length_toBits,ht,hs,pairLen,W,DHM.DHImpl.W,nn,Nb]
    unfold ciphertextBound at hx; omega
  · simp [localFields,Move.seq,Move.read,Move.softRead,Move.takeWord,Move.literal,Move.copy,Move.write,
      inputStore,st,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,ht,hs,
      ex,length_toBits,pairLen,Nb,W,DHM.DHImpl.W] at *
    unfold ciphertextBound at hx
    simp only [rawV,rawW,Nb] at hh1 hh2
    repeat' apply And.intro
    all_goals first | omega | simp [padPair,pairLen] at hp; omega

def localLineArgs : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 9 3 (by decide)).seq <|
  (Move.write 9 4 (by decide)).seq <|
  (Move.write 9 5 (by decide)).seq <|
  (Move.write 1 9 (by decide)).seq <|
  (Move.write 1 6 (by decide)).seq <|
  (Move.write 1 7 (by decide)).seq <|
  (Move.write 1 8 (by decide))

theorem bounded_localLineArgs : Bounded (fun C _ => (localLineArgs C).machine C) := by
  apply bounded_route; intro C; simp only [localLineArgs,Move.seq,Move.read,Move.write,Route.seq,Route.read,Route.write]; decide

theorem run_localLineArgs (v w a h real reject : List Bool) (hv : v.length = C.P.width)
    (hw : w.length = C.P.width) (ha : a.length = W C) (hh : h.length < Nb C)
    (hr : real.length < Nb C) (hd : reject.length < Nb C) :
    ((localLineArgs C).machine C).run (encodeTuple [v,w,a,h,real,reject]) =
      PMF.pure (encodeTuple [encodeTuple [v,w,a],h,real,reject]) := by
  have hs := width_le_Sz C
  rw [Move.run_machine]
  · simp [localLineArgs,Move.seq,Move.read,Move.write,inputStore,
      encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc]
  · simp [encodeTuple_cons,encodeTuple_nil,hv,hw,ha,W,DHM.DHImpl.W,nn,Nb] at *; omega
  · simp [localLineArgs,Move.seq,Move.read,Move.write,inputStore,encodeTuple_cons,encodeTuple_nil,
      peel_frame,peel_single,List.append_assoc,hv,hw,ha,W,DHM.DHImpl.W,Nb] at *; omega

end Foundations.CSM
