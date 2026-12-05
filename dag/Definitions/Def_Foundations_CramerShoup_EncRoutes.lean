import Definitions.Def_Foundations_CramerShoup_RouteSemantics

/-!
# Tuple layouts in the Cramer–Shoup encryption pipeline

The named blocks route bounded inputs to group exponentiation, the keyed hash,
the KDF and symmetric encryption. Each law identifies the entire output word.
-/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable (C : CramerShoup.Comp)

def encStart : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 4 (by decide) (by decide) (by decide)).seq <|
  (Move.read 10 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 11 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 20 (C.P.elt 0)).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.literal 20 (C.P.elt 1)).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 11).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 6).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 7).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 8).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 9).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 10).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 5).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 11).seq <|
  (Move.write 1 20 (by decide))

theorem encStart_weight : (encStart C).block.weight ≤ 1000 := by
  simp only [encStart, Move.seq, Move.read, Move.copy, Move.write, Move.literal, Route.seq, Route.read, Route.copy, Route.write, Route.literal]; decide

theorem run_encStart (s u h h1 h2 m beta : List Bool)
    (hl_s : s.length ≤ Sz C)
    (hl_u : u.length ≤ Sz C)
    (hl_h : h.length ≤ Sz C)
    (hl_h1 : h1.length ≤ Sz C)
    (hl_h2 : h2.length ≤ Sz C)
    (hl_m : m.length ≤ Sz C)
    (hl_beta : beta.length ≤ Sz C)
    : ((encStart C).machine C).run (encodeTuple [pwE C, encodeTuple [s, u, h, h1, h2], m, beta]) = PMF.pure (encodeTuple [C.P.elt 0, C.P.elt 1, beta, u, h, h1, h2, m, s, beta]) := by
  have hpos : 1 ≤ Sz C := by unfold Sz; omega
  have hl_pwE : (pwE C).length ≤ Sz C := by unfold Sz; omega
  have hl_gen : (C.P.elt 1).length ≤ Sz C := (length_elt _).le.trans (by have := width_le_Sz C; omega)
  have hl_one : (C.P.elt 0).length ≤ Sz C := (length_elt _).le.trans (by have := width_le_Sz C; omega)
  rw [Move.run_machine]
  · simp [encStart, Move.seq, Move.read, Move.write, Move.copy, Move.literal, inputStore,
      Prog.encodeTuple_cons, Prog.encodeTuple_nil, peel_frame, peel_single, List.append_assoc]
  · simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, nn, Nb]; omega
  · simp [encStart, Move.seq, Move.read, Move.write, Move.copy, Move.literal, inputStore,
      Prog.encodeTuple_cons, Prog.encodeTuple_nil, peel_frame, peel_single, List.append_assoc, Nb]
    <;> omega

def encSecond : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 10 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 20 (C.P.elt 0)).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 4).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 10).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 3).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 5).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 6).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 7).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 8).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 9).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 10).seq <|
  (Move.write 1 20 (by decide))

theorem encSecond_weight : (encSecond C).block.weight ≤ 1000 := by
  simp only [encSecond, Move.seq, Move.read, Move.copy, Move.write, Move.literal, Route.seq, Route.read, Route.copy, Route.write, Route.literal]; decide

theorem run_encSecond (v u h h1 h2 m s beta : List Bool)
    (hl_v : v.length ≤ Sz C)
    (hl_u : u.length ≤ Sz C)
    (hl_h : h.length ≤ Sz C)
    (hl_h1 : h1.length ≤ Sz C)
    (hl_h2 : h2.length ≤ Sz C)
    (hl_m : m.length ≤ Sz C)
    (hl_s : s.length ≤ Sz C)
    (hl_beta : beta.length ≤ Sz C)
    : ((encSecond C).machine C).run (encodeTuple [v, u, h, h1, h2, m, s, beta]) = PMF.pure (encodeTuple [C.P.elt 0, u, beta, v, h, h1, h2, m, s, beta]) := by
  have hpos : 1 ≤ Sz C := by unfold Sz; omega
  have hl_one : (C.P.elt 0).length ≤ Sz C := (length_elt _).le.trans (by have := width_le_Sz C; omega)
  rw [Move.run_machine]
  · simp [encSecond, Move.seq, Move.read, Move.write, Move.copy, Move.literal, inputStore,
      Prog.encodeTuple_cons, Prog.encodeTuple_nil, peel_frame, peel_single, List.append_assoc]
  · simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, nn, Nb]; omega
  · simp [encSecond, Move.seq, Move.read, Move.write, Move.copy, Move.literal, inputStore,
      Prog.encodeTuple_cons, Prog.encodeTuple_nil, peel_frame, peel_single, List.append_assoc, Nb]
    <;> omega

def encHash : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 10 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 20 (pwH C)).seq <|
  (Move.write 22 20 (by decide)).seq <|
  (Move.copy 20 9).seq <|
  (Move.write 22 20 (by decide)).seq <|
  (Move.copy 20 4).seq <|
  (Move.write 23 20 (by decide)).seq <|
  (Move.copy 20 3).seq <|
  (Move.write 23 20 (by decide)).seq <|
  (Move.write 22 23 (by decide)).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 20 4).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 3).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 5).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 6).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 7).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 8).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 10).seq <|
  (Move.write 1 20 (by decide))

theorem encHash_weight : (encHash C).block.weight ≤ 1000 := by
  simp only [encHash, Move.seq, Move.read, Move.copy, Move.write, Move.literal, Route.seq, Route.read, Route.copy, Route.write, Route.literal]; decide

theorem run_encHash (w v h h1 h2 m s beta : List Bool)
    (hl_w : w.length ≤ Sz C)
    (hl_v : v.length ≤ Sz C)
    (hl_h : h.length ≤ Sz C)
    (hl_h1 : h1.length ≤ Sz C)
    (hl_h2 : h2.length ≤ Sz C)
    (hl_m : m.length ≤ Sz C)
    (hl_s : s.length ≤ Sz C)
    (hl_beta : beta.length ≤ Sz C)
    : ((encHash C).machine C).run (encodeTuple [w, v, h, h1, h2, m, s, beta]) = PMF.pure (encodeTuple [encodeTuple [pwH C, s, encodeTuple [v, w]], v, w, h, h1, h2, m, beta]) := by
  have hpos : 1 ≤ Sz C := by unfold Sz; omega
  have hl_pwH : (pwH C).length ≤ Sz C := by unfold Sz; omega
  rw [Move.run_machine]
  · simp [encHash, Move.seq, Move.read, Move.write, Move.copy, Move.literal, inputStore,
      Prog.encodeTuple_cons, Prog.encodeTuple_nil, peel_frame, peel_single, List.append_assoc]
  · simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, nn, Nb]; omega
  · simp [encHash, Move.seq, Move.read, Move.write, Move.copy, Move.literal, inputStore,
      Prog.encodeTuple_cons, Prog.encodeTuple_nil, peel_frame, peel_single, List.append_assoc, Nb]
    <;> omega

def encMix : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 9 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 10 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 20 7).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 8).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 3).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 4).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 5).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 6).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 9).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 10).seq <|
  (Move.write 1 20 (by decide))

theorem encMix_weight : (encMix C).block.weight ≤ 1000 := by
  simp only [encMix, Move.seq, Move.read, Move.copy, Move.write, Move.literal, Route.seq, Route.read, Route.copy, Route.write, Route.literal]; decide

theorem run_encMix (dig v w h h1 h2 m beta : List Bool)
    (hl_dig : dig.length ≤ Sz C)
    (hl_v : v.length ≤ Sz C)
    (hl_w : w.length ≤ Sz C)
    (hl_h : h.length ≤ Sz C)
    (hl_h1 : h1.length ≤ Sz C)
    (hl_h2 : h2.length ≤ Sz C)
    (hl_m : m.length ≤ Sz C)
    (hl_beta : beta.length ≤ Sz C)
    : ((encMix C).machine C).run (encodeTuple [dig, v, w, h, h1, h2, m, beta]) = PMF.pure (encodeTuple [h1, h2, dig, v, w, h, m, beta]) := by
  have hpos : 1 ≤ Sz C := by unfold Sz; omega
  rw [Move.run_machine]
  · simp [encMix, Move.seq, Move.read, Move.write, Move.copy, Move.literal, inputStore,
      Prog.encodeTuple_cons, Prog.encodeTuple_nil, peel_frame, peel_single, List.append_assoc]
  · simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, nn, Nb]; omega
  · simp [encMix, Move.seq, Move.read, Move.write, Move.copy, Move.literal, inputStore,
      Prog.encodeTuple_cons, Prog.encodeTuple_nil, peel_frame, peel_single, List.append_assoc, Nb]
    <;> omega

def encTag : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 20 (C.P.elt 0)).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 3).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 8).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 4).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 5).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 6).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 7).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 8).seq <|
  (Move.write 1 20 (by decide))

theorem encTag_weight : (encTag C).block.weight ≤ 1000 := by
  simp only [encTag, Move.seq, Move.read, Move.copy, Move.write, Move.literal, Route.seq, Route.read, Route.copy, Route.write, Route.literal]; decide

theorem run_encTag (b v w h m beta : List Bool)
    (hl_b : b.length ≤ Sz C)
    (hl_v : v.length ≤ Sz C)
    (hl_w : w.length ≤ Sz C)
    (hl_h : h.length ≤ Sz C)
    (hl_m : m.length ≤ Sz C)
    (hl_beta : beta.length ≤ Sz C)
    : ((encTag C).machine C).run (encodeTuple [b, v, w, h, m, beta]) = PMF.pure (encodeTuple [C.P.elt 0, b, beta, v, w, h, m, beta]) := by
  have hpos : 1 ≤ Sz C := by unfold Sz; omega
  have hl_one : (C.P.elt 0).length ≤ Sz C := (length_elt _).le.trans (by have := width_le_Sz C; omega)
  rw [Move.run_machine]
  · simp [encTag, Move.seq, Move.read, Move.write, Move.copy, Move.literal, inputStore,
      Prog.encodeTuple_cons, Prog.encodeTuple_nil, peel_frame, peel_single, List.append_assoc]
  · simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, nn, Nb]; omega
  · simp [encTag, Move.seq, Move.read, Move.write, Move.copy, Move.literal, inputStore,
      Prog.encodeTuple_cons, Prog.encodeTuple_nil, peel_frame, peel_single, List.append_assoc, Nb]
    <;> omega

def encShared : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 20 (C.P.elt 0)).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 6).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 8).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 4).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 5).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 3).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 7).seq <|
  (Move.write 1 20 (by decide))

theorem encShared_weight : (encShared C).block.weight ≤ 1000 := by
  simp only [encShared, Move.seq, Move.read, Move.copy, Move.write, Move.literal, Route.seq, Route.read, Route.copy, Route.write, Route.literal]; decide

theorem run_encShared (zTag v w h m beta : List Bool)
    (hl_zTag : zTag.length ≤ Sz C)
    (hl_v : v.length ≤ Sz C)
    (hl_w : w.length ≤ Sz C)
    (hl_h : h.length ≤ Sz C)
    (hl_m : m.length ≤ Sz C)
    (hl_beta : beta.length ≤ Sz C)
    : ((encShared C).machine C).run (encodeTuple [zTag, v, w, h, m, beta]) = PMF.pure (encodeTuple [C.P.elt 0, h, beta, v, w, zTag, m]) := by
  have hpos : 1 ≤ Sz C := by unfold Sz; omega
  have hl_one : (C.P.elt 0).length ≤ Sz C := (length_elt _).le.trans (by have := width_le_Sz C; omega)
  rw [Move.run_machine]
  · simp [encShared, Move.seq, Move.read, Move.write, Move.copy, Move.literal, inputStore,
      Prog.encodeTuple_cons, Prog.encodeTuple_nil, peel_frame, peel_single, List.append_assoc]
  · simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, nn, Nb]; omega
  · simp [encShared, Move.seq, Move.read, Move.write, Move.copy, Move.literal, inputStore,
      Prog.encodeTuple_cons, Prog.encodeTuple_nil, peel_frame, peel_single, List.append_assoc, Nb]
    <;> omega

def encKdf : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 20 (pwK C)).seq <|
  (Move.write 22 20 (by decide)).seq <|
  (Move.copy 20 4).seq <|
  (Move.write 22 20 (by decide)).seq <|
  (Move.copy 20 3).seq <|
  (Move.write 22 20 (by decide)).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 20 4).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 5).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 6).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 7).seq <|
  (Move.write 1 20 (by decide))

theorem encKdf_weight : (encKdf C).block.weight ≤ 1000 := by
  simp only [encKdf, Move.seq, Move.read, Move.copy, Move.write, Move.literal, Route.seq, Route.read, Route.copy, Route.write, Route.literal]; decide

theorem run_encKdf (z v w zTag m : List Bool)
    (hl_z : z.length ≤ Sz C)
    (hl_v : v.length ≤ Sz C)
    (hl_w : w.length ≤ Sz C)
    (hl_zTag : zTag.length ≤ Sz C)
    (hl_m : m.length ≤ Sz C)
    : ((encKdf C).machine C).run (encodeTuple [z, v, w, zTag, m]) = PMF.pure (encodeTuple [encodeTuple [pwK C, v, z], v, w, zTag, m]) := by
  have hpos : 1 ≤ Sz C := by unfold Sz; omega
  have hl_pwK : (pwK C).length ≤ Sz C := by unfold Sz; omega
  rw [Move.run_machine]
  · simp [encKdf, Move.seq, Move.read, Move.write, Move.copy, Move.literal, inputStore,
      Prog.encodeTuple_cons, Prog.encodeTuple_nil, peel_frame, peel_single, List.append_assoc]
  · simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, nn, Nb]; omega
  · simp [encKdf, Move.seq, Move.read, Move.write, Move.copy, Move.literal, inputStore,
      Prog.encodeTuple_cons, Prog.encodeTuple_nil, peel_frame, peel_single, List.append_assoc, Nb]
    <;> omega

def encCipher : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 20 (pwC C)).seq <|
  (Move.write 22 20 (by decide)).seq <|
  (Move.copy 20 3).seq <|
  (Move.write 22 20 (by decide)).seq <|
  (Move.copy 20 7).seq <|
  (Move.write 22 20 (by decide)).seq <|
  (Move.write 1 22 (by decide)).seq <|
  (Move.copy 20 4).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 5).seq <|
  (Move.write 1 20 (by decide)).seq <|
  (Move.copy 20 6).seq <|
  (Move.write 1 20 (by decide))

theorem encCipher_weight : (encCipher C).block.weight ≤ 1000 := by
  simp only [encCipher, Move.seq, Move.read, Move.copy, Move.write, Move.literal, Route.seq, Route.read, Route.copy, Route.write, Route.literal]; decide

theorem run_encCipher (key v w zTag m : List Bool)
    (hl_key : key.length ≤ Sz C)
    (hl_v : v.length ≤ Sz C)
    (hl_w : w.length ≤ Sz C)
    (hl_zTag : zTag.length ≤ Sz C)
    (hl_m : m.length ≤ Sz C)
    : ((encCipher C).machine C).run (encodeTuple [key, v, w, zTag, m]) = PMF.pure (encodeTuple [encodeTuple [pwC C, key, m], v, w, zTag]) := by
  have hpos : 1 ≤ Sz C := by unfold Sz; omega
  have hl_pwC : (pwC C).length ≤ Sz C := by unfold Sz; omega
  rw [Move.run_machine]
  · simp [encCipher, Move.seq, Move.read, Move.write, Move.copy, Move.literal, inputStore,
      Prog.encodeTuple_cons, Prog.encodeTuple_nil, peel_frame, peel_single, List.append_assoc]
  · simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, nn, Nb]; omega
  · simp [encCipher, Move.seq, Move.read, Move.write, Move.copy, Move.literal, inputStore,
      Prog.encodeTuple_cons, Prog.encodeTuple_nil, peel_frame, peel_single, List.append_assoc, Nb]
    <;> omega

def encFinish : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 20 4).seq <|
  (Move.write 22 20 (by decide)).seq <|
  (Move.copy 20 5).seq <|
  (Move.write 22 20 (by decide)).seq <|
  (Move.copy 20 6).seq <|
  (Move.write 22 20 (by decide)).seq <|
  (Move.copy 20 3).seq <|
  (Move.write 22 20 (by decide)).seq <|
  (Move.write 1 22 (by decide))

theorem encFinish_weight : (encFinish C).block.weight ≤ 1000 := by
  simp only [encFinish, Move.seq, Move.read, Move.copy, Move.write, Move.literal, Route.seq, Route.read, Route.copy, Route.write, Route.literal]; decide

theorem run_encFinish (c v w zTag : List Bool)
    (hl_c : c.length ≤ Sz C)
    (hl_v : v.length ≤ Sz C)
    (hl_w : w.length ≤ Sz C)
    (hl_zTag : zTag.length ≤ Sz C)
    : ((encFinish C).machine C).run (encodeTuple [c, v, w, zTag]) = PMF.pure (encodeTuple [encodeTuple [v, w, zTag, c]]) := by
  have hpos : 1 ≤ Sz C := by unfold Sz; omega
  rw [Move.run_machine]
  · simp [encFinish, Move.seq, Move.read, Move.write, Move.copy, Move.literal, inputStore,
      Prog.encodeTuple_cons, Prog.encodeTuple_nil, peel_frame, peel_single, List.append_assoc]
  · simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, nn, Nb]; omega
  · simp [encFinish, Move.seq, Move.read, Move.write, Move.copy, Move.literal, inputStore,
      Prog.encodeTuple_cons, Prog.encodeTuple_nil, peel_frame, peel_single, List.append_assoc, Nb]
    <;> omega

end Foundations.CSM
