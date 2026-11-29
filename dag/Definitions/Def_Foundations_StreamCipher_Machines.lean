import Definitions.Def_Foundations_Compose
import Definitions.Def_Foundations_Impl_StreamCipher
import SigabaNeoStd.Machines.Prog.FrameOut

/-!
# The stream cipher of a PRG as explicit machines

Boneh–Shoup (v0.6), Section 3.2 (p. 48): for a PRG `G`, `E(k, m) = G(k)[0 .. |m| − 1] ⊕ m` and
`D(k, c) = G(k)[0 .. |c| − 1] ⊕ c`. This file builds, for **any** implementation `g` of
`Foundations.PRG` with outputs of `L ≥ 1` bits, explicit machines for `E` and `D` that run the
machine of `G` (`g.machine PRG.Alg.gen`, whatever its tapes and states) and proves that they have
the laws of the stream cipher (`IsStreamImpl`, `Def_Foundations_Impl_StreamCipher`) with a cost
linear in that of `g`.

**The machine** (`streamMachine`, used for both `E` and `D`) is the carry-along composition
`Carry.carry prepM G postM n₁` of `Def_Foundations_Compose`:

1. `prepM` (the framed tape program `prepProg pwG : XProg 9`) reads `encodeTuple [pw, k, m]`
   (the cipher's parameters, the key, the message) and writes
   `encodeTuple [encodeTuple [pwG, k], m]`, `pwG` the PRG's encoded parameters
   (`prepProg_law`): the frame reader `unfrP` three times, the constant `frame pwG` (`snocW`), and
   the frame writer `frameApP` three times;
2. `Carry.onFirst G n₁` runs `G` on `encodeTuple [pwG, k]` and keeps `frame m` aside: its output is
   `frame w ++ frame m`, `w` the output word of `G`;
3. `postM` (`postProg : XProg 8`) reads `frame w ++ frame m` with `w = frame r` and writes
   `encodeTuple [xorWord m r]` (`postProg_law`): `unfrP` three times, one `carry xorOp`, one
   `frameApP`.

For a well-formed `g` with `L ≥ 1` every output word `w` of `G` on a key of `ℓ` bits encodes a
single word `r` of `L` bits (`frame_dec1`), so `postM` sees exactly `frame (frame r) ++ frame m`.

**Main results.**

* `run_streamMachine`: on `encodeTuple [pw, k, m]` with `|k| = ℓ`, `|m| ≤ L`, the output law is
  `(G.run (encodeTuple [pwG, k])).map (fun w => encodeTuple [xorWord m (dec1 w)])`;
* `isStreamImpl_streamImpl`: the implementation `streamImpl` is a stream implementation;
* `cost_streamImpl_le`: `Cipher.cost (streamImpl …) ≤ streamC … * PRG.cost g`, the factor
  `streamC = 2 · carryFactor prepM postM n₁` depending only on `λ, λ', ℓ, L`.
* `zeroImpl`: for `L = 0` (messages are empty) the machine of `G` with the clock `0`, which outputs
  the empty word (`isStreamImpl_zeroImpl`, `cost_zeroImpl_le`).
-/

namespace Foundations.StreamCipher

open SigabaNeo SigabaNeo.Tape Cslib Turing OTP

/-! ### Writing a constant word -/

/-- Append the constant word `w` to tape `o`. -/
def snocW {k : ℕ} (o : Fin k) : List Bool → XProg k
  | [] => .prog (.prim (.copy o o))
  | b :: w => .seq (.prog (.prim (.snoc o b))) (snocW o w)

theorem law_snocW {k : ℕ} (o : Fin k) :
    ∀ (w : List Bool) (s : Store k), (snocW o w).law s = PMF.pure (Function.update s o (s o ++ w))
  | [], s => by
    rw [snocW, XProg.law_prim, Prog.apply_copy_self]
    simp
  | b :: w, s => by
    rw [snocW, XProg.law_seq, XProg.law_prim, PMF.pure_bind, law_snocW o w]
    simp [Prim.apply]

theorem wf_snocW {k : ℕ} (o : Fin k) : ∀ w, (snocW o w).WF
  | [] => trivial
  | _ :: w => ⟨trivial, wf_snocW o w⟩

theorem coinFree_snocW {k : ℕ} (o : Fin k) : ∀ w, (snocW o w).CoinFree
  | [] => rfl
  | _ :: w => XProg.coinFree_seq rfl (coinFree_snocW o w)

theorem law_seq_pure {k : ℕ} {p q : XProg k} {s t : Store k} (hp : p.law s = PMF.pure t) :
    (XProg.seq p q).law s = q.law t := by
  rw [XProg.law_seq, hp, PMF.pure_bind]

/-- The law of a relabelled frame reader. -/
theorem law_frame_unfrP {k : ℕ} {u : Fin 4 ↪ Fin k} (s : Store k) (w r : List Bool)
    (h0 : s (u 0) = MultiTapeTM.frame w ++ r) (h3 : s (u 3) = []) :
    (XProg.frame u (.prog Prog.unfrP)).law s =
      PMF.pure (Function.update (Function.update (Function.update s (u 0) r) (u 1)
        (s (u 1) ++ w)) (u 2) []) := by
  rw [Kit.law_eq_run_flat_of_coinFree (XProg.frame u (.prog Prog.unfrP)) Prog.coinFree_unfrP]
  exact congrArg PMF.pure (Kit.run_map_unfrP u.injective s w r h0 h3)

/-! ### The preparation -/

/-- The frame reader from tape `0` to tape `1` (counter `4`, flag `5`). -/
def pA : Fin 4 ↪ Fin 9 := ⟨![0, 1, 4, 5], by decide⟩
/-- The frame reader from tape `0` to tape `2`. -/
def pK : Fin 4 ↪ Fin 9 := ⟨![0, 2, 4, 5], by decide⟩
/-- The frame reader from tape `0` to tape `3`. -/
def pM : Fin 4 ↪ Fin 9 := ⟨![0, 3, 4, 5], by decide⟩

/-- **The preparation**: on `encodeTuple [pw, k, m]` (tape `0`), read `pw` (tape `1`), `k`
(tape `2`), `m` (tape `3`); write `frame pwG ++ frame k` on tape `6`; write its frame, then the
frame of `m`, on tape `7` (stream `8`, counter `4`). -/
def prepProg (pwG : List Bool) : XProg 9 :=
  .seq (.frame pA (.prog Prog.unfrP)) <|
  .seq (.frame pK (.prog Prog.unfrP)) <|
  .seq (.frame pM (.prog Prog.unfrP)) <|
  .seq (snocW 6 (MultiTapeTM.frame pwG)) <|
  .seq (XProg.frameApP 6 2 8 4) <|
  .seq (XProg.frameApP 7 6 8 4) (XProg.frameApP 7 3 8 4)

theorem prepProg_wf (pwG : List Bool) : (prepProg pwG).WF :=
  ⟨Prog.wf_unfrP, Prog.wf_unfrP, Prog.wf_unfrP, wf_snocW _ _,
    XProg.wf_frameApP (by decide) (by decide), XProg.wf_frameApP (by decide) (by decide),
    XProg.wf_frameApP (by decide) (by decide)⟩

theorem prepProg_coinFree (pwG : List Bool) : (prepProg pwG).CoinFree :=
  XProg.coinFree_seq rfl <| XProg.coinFree_seq rfl <| XProg.coinFree_seq rfl <|
    XProg.coinFree_seq (coinFree_snocW _ _) <| XProg.coinFree_seq rfl <| XProg.coinFree_seq rfl rfl

/-- **The law of the preparation.** -/
theorem prepProg_law (pwG pw k m : List Bool) :
    ∃ s, (prepProg pwG).law (inputStore 0 (encodeTuple [pw, k, m])) = PMF.pure s ∧
      s 7 = encodeTuple [encodeTuple [pwG, k], m] := by
  set s0 := inputStore (0 : Fin 9) (encodeTuple [pw, k, m]) with hs0
  have h1 := law_frame_unfrP (u := pA) s0 pw (encodeTuple [k, m])
    (by simp [pA, hs0, inputStore, Prog.encodeTuple_cons]) (by simp [pA, hs0, inputStore])
  set s1 := Function.update (Function.update (Function.update s0 (pA 0) (encodeTuple [k, m]))
    (pA 1) (s0 (pA 1) ++ pw)) (pA 2) [] with hs1
  have h2 := law_frame_unfrP (u := pK) s1 k (encodeTuple [m])
    (by simp [pA, pK, hs1, Prog.encodeTuple_cons]) (by simp [pA, pK, hs1, hs0, inputStore])
  set s2 := Function.update (Function.update (Function.update s1 (pK 0) (encodeTuple [m]))
    (pK 1) (s1 (pK 1) ++ k)) (pK 2) [] with hs2
  have h3 := law_frame_unfrP (u := pM) s2 m []
    (by simp [pK, pM, hs2, Prog.encodeTuple_single]) (by simp [pA, pK, pM, hs2, hs1, hs0, inputStore])
  set s3 := Function.update (Function.update (Function.update s2 (pM 0) []) (pM 1)
    (s2 (pM 1) ++ m)) (pM 2) [] with hs3
  have h4 := law_snocW (6 : Fin 9) (MultiTapeTM.frame pwG) s3
  set s4 := Function.update s3 6 (s3 6 ++ MultiTapeTM.frame pwG) with hs4
  have h5 := XProg.law_frameApP (r := (6 : Fin 9)) (a := 2) (S := 8) (c := 4) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) s4
    (by simp [hs4, hs3, hs2, hs1, hs0, pA, pK, pM, inputStore])
    (by simp [hs4, hs3, pM])
  set s5 := Function.update s4 6 (s4 6 ++ MultiTapeTM.frame (s4 2)) with hs5
  have h6 := XProg.law_frameApP (r := (7 : Fin 9)) (a := 6) (S := 8) (c := 4) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) s5
    (by simp [hs5, hs4, hs3, hs2, hs1, hs0, pA, pK, pM, inputStore])
    (by simp [hs5, hs4, hs3, pM])
  set s6 := Function.update s5 7 (s5 7 ++ MultiTapeTM.frame (s5 6)) with hs6
  have h7 := XProg.law_frameApP (r := (7 : Fin 9)) (a := 3) (S := 8) (c := 4) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) s6
    (by simp [hs6, hs5, hs4, hs3, hs2, hs1, hs0, pA, pK, pM, inputStore])
    (by simp [hs6, hs5, hs4, hs3, pM])
  refine ⟨Function.update s6 7 (s6 7 ++ MultiTapeTM.frame (s6 3)), ?_, ?_⟩
  · rw [prepProg, law_seq_pure h1, law_seq_pure h2, law_seq_pure h3, law_seq_pure h4,
      law_seq_pure h5, law_seq_pure h6, h7]
  · simp [hs6, hs5, hs4, hs3, hs2, hs1, hs0, pA, pK, pM, inputStore, Prog.encodeTuple_cons,
      Prog.encodeTuple_nil]

/-! ### The post-processing -/

/-- The frame reader from tape `0` to tape `1` (counter `4`, flag `5`). -/
def qW : Fin 4 ↪ Fin 8 := ⟨![0, 1, 4, 5], by decide⟩
/-- The frame reader from tape `1` to tape `2`. -/
def qR : Fin 4 ↪ Fin 8 := ⟨![1, 2, 4, 5], by decide⟩
/-- The frame reader from tape `0` to tape `3`. -/
def qM : Fin 4 ↪ Fin 8 := ⟨![0, 3, 4, 5], by decide⟩

/-- **The post-processing**: on `frame w ++ frame m` (tape `0`), read `w` (tape `1`), the word
`r` framed in `w` (tape `2`) and `m` (tape `3`); XOR `r` into `m`; write its frame on tape `6`
(stream `7`, counter `4`). -/
def postProg : XProg 8 :=
  .seq (.frame qW (.prog Prog.unfrP)) <|
  .seq (.frame qR (.prog Prog.unfrP)) <|
  .seq (.frame qM (.prog Prog.unfrP)) <|
  .seq (.prog (.prim (.carry xorOp 3 2))) (XProg.frameApP 6 3 7 4)

theorem postProg_wf : postProg.WF :=
  ⟨Prog.wf_unfrP, Prog.wf_unfrP, Prog.wf_unfrP, trivial,
    XProg.wf_frameApP (by decide) (by decide)⟩

theorem postProg_coinFree : postProg.CoinFree := rfl

/-- **The law of the post-processing.** -/
theorem postProg_law (r m : List Bool) :
    ∃ s, postProg.law (inputStore 0 (MultiTapeTM.frame (MultiTapeTM.frame r) ++
        MultiTapeTM.frame m)) = PMF.pure s ∧ s 6 = encodeTuple [xorWord m r] := by
  set t0 := inputStore (0 : Fin 8) (MultiTapeTM.frame (MultiTapeTM.frame r) ++ MultiTapeTM.frame m)
    with ht0
  have h1 := law_frame_unfrP (u := qW) t0 (MultiTapeTM.frame r) (MultiTapeTM.frame m)
    (by simp [qW, ht0, inputStore]) (by simp [qW, ht0, inputStore])
  set t1 := Function.update (Function.update (Function.update t0 (qW 0) (MultiTapeTM.frame m))
    (qW 1) (t0 (qW 1) ++ MultiTapeTM.frame r)) (qW 2) [] with ht1
  have h2 := law_frame_unfrP (u := qR) t1 r []
    (by simp [qW, qR, ht1, ht0, inputStore]) (by simp [qW, qR, ht1, ht0, inputStore])
  set t2 := Function.update (Function.update (Function.update t1 (qR 0) []) (qR 1)
    (t1 (qR 1) ++ r)) (qR 2) [] with ht2
  have h3 := law_frame_unfrP (u := qM) t2 m []
    (by simp [qW, qR, qM, ht2, ht1]) (by simp [qW, qR, qM, ht2, ht1, ht0, inputStore])
  set t3 := Function.update (Function.update (Function.update t2 (qM 0) []) (qM 1)
    (t2 (qM 1) ++ m)) (qM 2) [] with ht3
  have h4 := XProg.law_prim (Prim.carry xorOp (3 : Fin 8) 2) t3
  set t4 := (Prim.carry xorOp (3 : Fin 8) 2).apply t3 with ht4
  have h5 := XProg.law_frameApP (r := (6 : Fin 8)) (a := 3) (S := 7) (c := 4) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) t4
    (by simp [ht4, Prim.apply, ht3, ht2, ht1, ht0, qW, qR, qM, inputStore])
    (by simp [ht4, Prim.apply, ht3, qM])
  refine ⟨Function.update t4 6 (t4 6 ++ MultiTapeTM.frame (t4 3)), ?_, ?_⟩
  · rw [postProg, law_seq_pure h1, law_seq_pure h2, law_seq_pure h3, law_seq_pure h4, h5]
  · simp [ht4, Prim.apply, ht3, ht2, ht1, ht0, qW, qR, qM, inputStore, xorWord,
      Prog.encodeTuple_single]


/-! ### The machines -/

theorem length_encodeTuple_three (a b c : List Bool) :
    (encodeTuple [a, b, c]).length = 2 * a.length + 2 * b.length + 2 * c.length + 3 := by
  simp only [Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.length_append, Prog.length_frame,
    List.length_nil]
  ring

theorem length_encodeTuple_two (a b : List Bool) :
    (encodeTuple [a, b]).length = 2 * a.length + 2 * b.length + 2 := by
  simp only [Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.length_append, Prog.length_frame,
    List.length_nil]
  ring

section Machines

variable (secBits secBits' seedLen outLen : ℕ)

/-- The encoded parameters of the cipher. -/
def cipherPw : List Bool := Cipher.paramsWord (params secBits seedLen outLen)

/-- The encoded parameters of the PRG. -/
def prgPw : List Bool := PRG.paramsWord (prgParams secBits' seedLen outLen)

/-- The bound on the inputs of the preparation. -/
def prepBound : ℕ := 2 * (cipherPw secBits seedLen outLen).length + 2 * seedLen + 2 * outLen + 3

/-- The bound on the inputs of `onFirst`. -/
def carryBound : ℕ :=
  2 * (2 * (prgPw secBits' seedLen outLen).length + 2 * seedLen + 2) + 2 * outLen + 2

/-- The bound on the inputs of the post-processing. -/
def postBound : ℕ := 6 * outLen + 4

/-- The machine of the preparation. -/
noncomputable def prepM : Machine :=
  (prepProg (prgPw secBits' seedLen outLen)).toMachineT 0 7 (prepBound secBits seedLen outLen)

/-- The machine of the post-processing. -/
noncomputable def postM : Machine := postProg.toMachineT 0 6 (postBound outLen)

/-- **The machine of `E` and `D`**: the preparation, `G` with the message carried along, the
post-processing. -/
noncomputable def streamMachine (G : Machine) : Machine :=
  Carry.carry (prepM secBits secBits' seedLen outLen) G (postM outLen)
    (carryBound secBits' seedLen outLen)

theorem prepM_run (k m : List Bool) (hk : k.length = seedLen) (hm : m.length ≤ outLen) :
    (prepM secBits secBits' seedLen outLen).run (encodeTuple [cipherPw secBits seedLen outLen, k, m]) =
      PMF.pure (encodeTuple [encodeTuple [prgPw secBits' seedLen outLen, k], m]) := by
  obtain ⟨s, hs, h7⟩ := prepProg_law (prgPw secBits' seedLen outLen)
    (cipherPw secBits seedLen outLen) k m
  rw [prepM, XProg.run_toMachineT _ (prepProg_wf _) _ _ _ _
    (by rw [length_encodeTuple_three, prepBound]; omega), hs, PMF.pure_map, h7]

theorem postM_run (r m : List Bool) (hr : r.length = outLen) (hm : m.length ≤ outLen) :
    (postM outLen).run (MultiTapeTM.frame (MultiTapeTM.frame r) ++ MultiTapeTM.frame m) =
      PMF.pure (encodeTuple [xorWord m r]) := by
  obtain ⟨s, hs, h6⟩ := postProg_law r m
  rw [postM, XProg.run_toMachineT _ postProg_wf _ _ _ _
    (by simp only [List.length_append, Prog.length_frame]; rw [postBound]; omega), hs,
    PMF.pure_map, h6]

theorem deterministic_streamMachine (G : Machine) (hG : G.Deterministic) :
    (streamMachine secBits secBits' seedLen outLen G).Deterministic :=
  Carry.deterministic_carry _ _ _ _
    (XProg.deterministic_toMachineT _ (prepProg_coinFree _) _ _ _) hG
    (XProg.deterministic_toMachineT _ postProg_coinFree _ _ _)

end Machines

/-! ### Output words of a well-formed PRG -/

/-- The word decoded from an output word of `G` (`PRG.gen` reads it so). -/
noncomputable def dec1 (w : List Bool) : List Bool := (decodeTuple 1 w).getD 0 []

/-- An output word that decodes to a nonempty word is its frame. -/
theorem frame_dec1 (w : List Bool) (h : dec1 w ≠ []) : w = MultiTapeTM.frame (dec1 w) := by
  unfold dec1 decodeTuple at *
  split_ifs at * with hw
  · obtain ⟨hl, he⟩ := Classical.choose_spec hw
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hl
    rw [ha] at he ⊢
    rw [← he, Prog.encodeTuple_single]
    rfl
  · exact absurd rfl h

theorem decodeTuple_one_nil : decodeTuple 1 [] = [[]] := by
  unfold decodeTuple
  split_ifs with h
  · exfalso
    obtain ⟨xs, hl, he⟩ := h
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hl
    have := congrArg List.length he
    rw [Prog.encodeTuple_single, Prog.length_frame] at this
    simp at this
  · rfl

theorem gen_eq_map (pG : PRG.Params) (g : Impl PRG.sig) (k : List Bool) :
    PRG.gen pG g k =
      ((g.machine PRG.Alg.gen).run (encodeTuple [PRG.paramsWord pG, k])).map dec1 := by
  simp only [PRG.gen, out1, Impl.run, PMF.map_comp]
  rfl

theorem cipher_outputs_length (a : Cipher.Alg) : (Cipher.sig a).outputs.length = 1 := by
  unfold Cipher.sig; split_ifs <;> rfl

theorem out1_cipher (impl : Impl Cipher.sig) (a : Cipher.Alg) (pw : List Bool)
    (xs : List (List Bool)) :
    out1 impl a pw xs = ((impl.machine a).run (encodeTuple (pw :: xs))).map dec1 := by
  simp only [out1, Impl.run, PMF.map_comp, cipher_outputs_length]
  rfl

/-! ### The implementation -/

section Impl

variable (secBits secBits' seedLen outLen : ℕ)

/-- **The run of the stream machine** on `(pw, k, m)`, for a well-formed `g` with outputs of
`L ≥ 1` bits. -/
theorem run_streamMachine (g : Impl PRG.sig)
    (hWF : PRG.WellFormed (prgParams secBits' seedLen outLen) g) (hL : 0 < outLen)
    (k m : List Bool) (hk : k.length = seedLen) (hm : m.length ≤ outLen) :
    (streamMachine secBits secBits' seedLen outLen (g.machine PRG.Alg.gen)).run
        (encodeTuple [cipherPw secBits seedLen outLen, k, m]) =
      ((g.machine PRG.Alg.gen).run (encodeTuple [prgPw secBits' seedLen outLen, k])).map
        (fun w => encodeTuple [xorWord m (dec1 w)]) := by
  rw [streamMachine, Carry.run_carry_tuple _ _ _ _ _ _ [m] (prepM_run _ _ _ _ k m hk hm)
    (by rw [length_encodeTuple_two, length_encodeTuple_two, carryBound]; omega),
    ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  have hlen : (dec1 w).length = outLen := by
    refine hWF k hk (dec1 w) ?_
    rw [gen_eq_map]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨w, hw, rfl⟩
  have hne : dec1 w ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen; omega
  rw [Function.comp_apply, Prog.encodeTuple_cons, Prog.encodeTuple_single, frame_dec1 w hne,
    postM_run outLen (dec1 w) m hlen hm, ← frame_dec1 w hne]

/-- **The stream cipher of `g` as an implementation**: `E` and `D` are both `streamMachine`. -/
noncomputable def streamImpl (g : Impl PRG.sig) : Impl Cipher.sig where
  machine _ := streamMachine secBits secBits' seedLen outLen (g.machine PRG.Alg.gen)
  deterministic _ _ :=
    deterministic_streamMachine _ _ _ _ _ (g.deterministic PRG.Alg.gen rfl)

theorem out1_streamImpl (g : Impl PRG.sig)
    (hWF : PRG.WellFormed (prgParams secBits' seedLen outLen) g) (hL : 0 < outLen)
    (a : Cipher.Alg) (k m : List Bool) (hk : k.length = seedLen) (hm : m.length ≤ outLen) :
    out1 (streamImpl secBits secBits' seedLen outLen g) a
        (Cipher.paramsWord (params secBits seedLen outLen)) [k, m] =
      (PRG.gen (prgParams secBits' seedLen outLen) g k).map (xorWord m) := by
  rw [out1_cipher, gen_eq_map]
  have e := run_streamMachine secBits secBits' seedLen outLen g hWF hL k m hk hm
  rw [cipherPw] at e
  simp only [streamImpl]
  rw [e, PMF.map_comp, PMF.map_comp]
  congr 1
  funext w
  have hdec : ∀ y : List Bool, decodeTuple 1 (encodeTuple [y]) = [y] :=
    fun y => decodeTuple_encodeTuple [y]
  simp only [Function.comp_apply, dec1, hdec]
  rfl

/-- **The stream implementation has the laws of the stream cipher** (for `L ≥ 1`). -/
theorem isStreamImpl_streamImpl (g : Impl PRG.sig)
    (hWF : PRG.WellFormed (prgParams secBits' seedLen outLen) g) (hL : 0 < outLen) :
    IsStreamImpl (params secBits seedLen outLen) (prgParams secBits' seedLen outLen) g
      (streamImpl secBits secBits' seedLen outLen g) := by
  intro k hk
  refine ⟨fun m hm => ?_, fun c hc => ?_⟩
  · exact out1_streamImpl secBits secBits' seedLen outLen g hWF hL _ k m hk
      (isMsg_params.mp hm)
  · exact out1_streamImpl secBits secBits' seedLen outLen g hWF hL _ k c hk hc

/-- The cost factor of the stream implementation. -/
noncomputable def streamC : ℕ :=
  2 * Carry.carryFactor (prepM secBits secBits' seedLen outLen) (postM outLen)
    (carryBound secBits' seedLen outLen)

/-- **The cost of the stream implementation**: linear in that of `g`. -/
theorem cost_streamImpl_le (g : Impl PRG.sig) :
    Cipher.cost (streamImpl secBits secBits' seedLen outLen g) ≤
      streamC secBits secBits' seedLen outLen * PRG.cost g := by
  have h := Carry.cost_carry_le (prepM secBits secBits' seedLen outLen) (g.machine PRG.Alg.gen)
    (postM outLen) (carryBound secBits' seedLen outLen)
  have e : Cipher.cost (streamImpl secBits secBits' seedLen outLen g) =
      2 * (streamMachine secBits secBits' seedLen outLen (g.machine PRG.Alg.gen)).cost := by
    simp only [Cipher.cost, streamImpl, Machine.cost]; ring
  have e2 : PRG.cost g = (g.machine PRG.Alg.gen).cost := rfl
  rw [e, e2, streamC, streamMachine]
  calc 2 * (Carry.carry _ _ _ _).cost
      ≤ 2 * (Carry.carryFactor (prepM secBits secBits' seedLen outLen) (postM outLen)
          (carryBound secBits' seedLen outLen) * (g.machine PRG.Alg.gen).cost) :=
        Nat.mul_le_mul_left _ h
    _ = _ := by ring

end Impl

/-! ### Messages of `0` bits -/

/-- A machine stopped at once: it outputs the empty word. -/
def zeroMachine (G : Machine) : Machine := ⟨G.tapes, G.states, G.machine, 0⟩

theorem run_zeroMachine (G : Machine) (x : List Bool) : (zeroMachine G).run x = PMF.pure [] := by
  rw [Machine.run_eq_law]
  simp [zeroMachine, MultiTapeMachine.initialConfig]

/-- For `L = 0`: `E` and `D` output the empty word at once. -/
noncomputable def zeroImpl (g : Impl PRG.sig) : Impl Cipher.sig where
  machine _ := zeroMachine (g.machine PRG.Alg.gen)
  deterministic _ _ := g.deterministic PRG.Alg.gen rfl

theorem isStreamImpl_zeroImpl (secBits secBits' seedLen : ℕ) (g : Impl PRG.sig) :
    IsStreamImpl (params secBits seedLen 0) (prgParams secBits' seedLen 0) g (zeroImpl g) := by
  have key : ∀ (a : Cipher.Alg) (k m : List Bool), m.length ≤ 0 →
      out1 (zeroImpl g) a (Cipher.paramsWord (params secBits seedLen 0)) [k, m] =
        (PRG.gen (prgParams secBits' seedLen 0) g k).map (xorWord m) := by
    intro a k m hm
    obtain rfl : m = [] := List.length_eq_zero_iff.mp (by omega)
    rw [out1_cipher]
    simp only [zeroImpl, run_zeroMachine, PMF.pure_map, dec1, decodeTuple_one_nil]
    rw [show xorWord [] = Function.const _ ([] : List Bool) from funext fun _ => rfl,
      PMF.map_const]
    rfl
  intro k _
  exact ⟨fun m hm => key _ k m (isMsg_params.mp hm), fun c hc => key _ k c hc⟩

theorem cost_zeroImpl_le (g : Impl PRG.sig) : Cipher.cost (zeroImpl g) ≤ 2 * PRG.cost g := by
  simp only [Cipher.cost, zeroImpl, zeroMachine, PRG.cost, Machine.descLen]
  omega

end Foundations.StreamCipher
