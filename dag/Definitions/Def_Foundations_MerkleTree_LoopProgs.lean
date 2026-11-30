import Definitions.Def_Foundations_MerkleTree_Stack
import Definitions.Def_Foundations_MerkleDamgard_LoopProgs

/-!
# The glue program of the Merkle tree loop machines

Boneh–Shoup (v0.6), Section 8.9. The loop machines of the Merkle tree computations
(`Def_Foundations_MerkleTree_LoopMachine`) re-enter one copy of the hash machine; between two of
its runs the glue `R = tR pwh` (a framed tape program on the `17` tapes of
`Def_Foundations_MerkleDamgard_LoopProgs`, reusing its atomic operations `unfrX`, `appFr`, the
canonical stores `cs2` and the quadratic clocks `P2`) performs one round of the stack interpreter
`MTS.stepA` (`Def_Foundations_MerkleTree_Stack`).

**The state word** between rounds (`tStW pwh Λ aux A`):
`encodeTuple [hin, Λ, ⟨Q⟩, ⟨S⟩, opsW ops, aux, ⟨ri⟩, ⟨ro⟩]` with `⟨·⟩ = encodeTuple`,
`hin = encodeTuple [pw_h, Λ, z]` the next input of the hash machine if a round is pending, `[]`
if idle; `opsW` writes each operation as two bits.

**The program.** Tapes: `0` input, `1` the hash output `w`, `2` `⟨ro⟩`, `3` `Λ`, `4` `⟨Q⟩`,
`5` `⟨S⟩`, `6` the operations, `9` output, `10` scratch / `hin`, `11` `z`, `15` `aux`,
`16` `⟨ri⟩`. `tR` parses the input; in the first round (input `frame w ++ encodeTuple
[Λ, ⟨Q⟩, ⟨S⟩, opsW ops, aux]`) it ignores `w`; in later rounds (input `frame w ++` the state word
without `hin`) it pushes `w = frame (h z)` on the stack and appends it to `⟨ro⟩` (`pushB`); then
it dispatches the next operation (`opB`: `L`, `M`, `S b` by the two bits), records `z` and writes
`hin` (`actB`), or stays idle when no operation is left; finally it writes the state word
(`writeB`).

* `run_tR_init`, `run_tR_step`: the laws of the glue (first round, later rounds);
* `run_tQ`: the final program `tQ` writes `encodeTuple [aux, ⟨S⟩, ⟨ri⟩, ⟨ro⟩]`;
* `p2_tR`, `p2_tQ`: quadratic clocks.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.MerkleTree.MTL

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.MerkleDamgard.MDL Foundations.MerkleTree.MTS

/-- The operations as a word: two bits each. -/
def opsW (ops : List Op) : List Bool := ops.flatMap (fun o => [o.1, o.2])

theorem opsW_cons (o : Op) (os : List Op) : opsW (o :: os) = o.1 :: o.2 :: opsW os := rfl

/-- `r := r ++ a` (scratch `13`, `14`). -/
def appR (r a : Fin 17) (h : Function.Injective (eA r a)) : XProg 17 :=
  .frame ⟨eA r a, h⟩ (.prog MLoop.appP)

/-- No operation. -/
def skipP : XProg 17 := .prog (.prim (.copy 0 0))

/-! ### The operations on canonical stores -/

section CS

variable {x w g l p a t o h y c b : List Bool}

theorem cs_skip : Prog.run (XProg.flat skipP) (cs2 x w g l p a t o h y c b) =
    cs2 x w g l p a t o h y c b := by
  simp only [skipP, XProg.flat, Prog.run_prim, Prim.apply]
  exact Function.update_eq_self _ _

theorem u0_15 (v r : List Bool) : Prog.run (XProg.flat (unfrX 0 15 (by decide)))
    (cs2 (MultiTapeTM.frame v ++ r) w g l p a t o h y c b) = cs2 r w g l p a t o h y (c ++ v) b := by
  rw [run_unfrX 0 15 _ _ v r rfl rfl, upd0, upd15, upd7]; rfl

theorem u0_16 (v r : List Bool) : Prog.run (XProg.flat (unfrX 0 16 (by decide)))
    (cs2 (MultiTapeTM.frame v ++ r) w g l p a t o h y c b) = cs2 r w g l p a t o h y c (b ++ v) := by
  rw [run_unfrX 0 16 _ _ v r rfl rfl, upd0, upd16, upd7]; rfl

theorem u4_11 (v r : List Bool) : Prog.run (XProg.flat (unfrX 4 11 (by decide)))
    (cs2 x w g l (MultiTapeTM.frame v ++ r) a t o h y c b) = cs2 x w g l r a t o h (y ++ v) c b := by
  rw [run_unfrX 4 11 _ _ v r rfl rfl, upd4, upd11, upd7]; rfl

theorem u5_10 (v r : List Bool) : Prog.run (XProg.flat (unfrX 5 10 (by decide)))
    (cs2 x w g l p (MultiTapeTM.frame v ++ r) t o h y c b) = cs2 x w g l p r t o (h ++ v) y c b := by
  rw [run_unfrX 5 10 _ _ v r rfl rfl, upd5, upd10, upd7]; rfl

theorem u5_11 (v r : List Bool) : Prog.run (XProg.flat (unfrX 5 11 (by decide)))
    (cs2 x w g l p (MultiTapeTM.frame v ++ r) t o h y c b) = cs2 x w g l p r t o h (y ++ v) c b := by
  rw [run_unfrX 5 11 _ _ v r rfl rfl, upd5, upd11, upd7]; rfl

theorem a2_1 : Prog.run (XProg.flat (appR 2 1 (by decide))) (cs2 x w g l p a t o h y c b) =
    cs2 x w (g ++ w) l p a t o h y c b := by
  simp only [appR, XProg.flat, Function.Embedding.coeFn_mk]
  rw [MLoop.run_map_appP (by decide)]; funext i; fin_cases i <;> rfl

theorem a1_5 : Prog.run (XProg.flat (appR 1 5 (by decide))) (cs2 x w g l p a t o h y c b) =
    cs2 x (w ++ a) g l p a t o h y c b := by
  simp only [appR, XProg.flat, Function.Embedding.coeFn_mk]
  rw [MLoop.run_map_appP (by decide)]; funext i; fin_cases i <;> rfl

theorem a11_10 : Prog.run (XProg.flat (appR 11 10 (by decide))) (cs2 x w g l p a t o h y c b) =
    cs2 x w g l p a t o h (y ++ h) c b := by
  simp only [appR, XProg.flat, Function.Embedding.coeFn_mk]
  rw [MLoop.run_map_appP (by decide)]; funext i; fin_cases i <;> rfl

theorem c5_1 : Prog.run (XProg.flat (.prog (.prim (.copy 5 1)))) (cs2 x w g l p a t o h y c b) =
    cs2 x w g l p w t o h y c b := by
  simp only [XProg.flat, Prog.run_prim, Prim.apply]; rw [upd5]; rfl

theorem cl10 : Prog.run (XProg.flat (.prog (.prim (.clear 10)))) (cs2 x w g l p a t o h y c b) =
    cs2 x w g l p a t o [] y c b := by
  simp only [XProg.flat, Prog.run_prim, Prim.apply]; rw [upd10]

theorem tl6 : Prog.run (XProg.flat (.prog (.prim (.tail 6)))) (cs2 x w g l p a t o h y c b) =
    cs2 x w g l p a t.tail o h y c b := by
  simp only [XProg.flat, Prog.run_prim, Prim.apply]; rw [upd6]; rfl

theorem pw10 (v : List Bool) : Prog.run (XProg.flat (.prog (Prog.putW 10 v)))
    (cs2 x w g l p a t o h y c b) = cs2 x w g l p a t o v y c b := by
  simp only [XProg.flat]; rw [Prog.run_putW, upd10]

theorem af (r j : Fin 17) (hj : Function.Injective (eA r 12)) (hr7 : r ≠ 7) (hr8 : r ≠ 8) :
    Prog.run (XProg.flat (appFr r j hj)) (cs2 x w g l p a t o h y c b) =
      Function.update (cs2 x w g l p a t o h y c b) r
        (cs2 x w g l p a t o h y c b r ++ MultiTapeTM.frame (cs2 x w g l p a t o h y c b j)) :=
  cs_appFr r j hj hr7 hr8

end CS

/-! ### The program -/

/-- Parse the first six frames: `w`, `Λ`, `⟨Q⟩`, `⟨S⟩`, the operations, `aux`. -/
def parseB : XProg 17 :=
  .seq (unfrX 0 1 (by decide)) <| .seq (unfrX 0 3 (by decide)) <| .seq (unfrX 0 4 (by decide)) <|
  .seq (unfrX 0 5 (by decide)) <| .seq (unfrX 0 6 (by decide)) (unfrX 0 15 (by decide))

/-- Later rounds: parse `⟨ri⟩`, `⟨ro⟩`; push `w` on the stack and append it to `⟨ro⟩`. -/
def pushB : XProg 17 :=
  .seq (unfrX 0 16 (by decide)) <| .seq (unfrX 0 2 (by decide)) <|
  .seq (appR 2 1 (by decide)) <| .seq (appR 1 5 (by decide)) (.prog (.prim (.copy 5 1)))

/-- `L`: `z := pop Q`. -/
def lB : XProg 17 := unfrX 4 11 (by decide)

/-- `M`: `r := pop S`, `l := pop S`, `z := l ++ r`. -/
def mB : XProg 17 :=
  .seq (unfrX 5 10 (by decide)) <| .seq (unfrX 5 11 (by decide)) <|
  .seq (appR 11 10 (by decide)) (.prog (.prim (.clear 10)))

/-- `S false`: `z := pop S ++ pop Q`. -/
def s0B : XProg 17 := .seq (unfrX 5 11 (by decide)) (unfrX 4 11 (by decide))

/-- `S true`: `z := pop Q ++ pop S`. -/
def s1B : XProg 17 := .seq (unfrX 4 11 (by decide)) (unfrX 5 11 (by decide))

/-- Drop one bit of the operations. -/
def tl6P : XProg 17 := .prog (.prim (.tail 6))

/-- **Dispatch** by the two bits of the next operation. -/
def opB : XProg 17 :=
  .ifBit 6 (.seq tl6P (.ifBit 6 (.seq tl6P s1B) (.seq tl6P s0B)))
    (.seq tl6P (.ifBit 6 (.seq tl6P mB) (.seq tl6P lB)))

/-- Record `z` and write `hin = encodeTuple [pw_h, Λ, z]`. -/
def actB (pwh : List Bool) : XProg 17 :=
  .seq (appFr 16 11 (by decide)) <| .seq (.prog (Prog.putW 10 (MultiTapeTM.frame pwh))) <|
  .seq (appFr 10 3 (by decide)) (appFr 10 11 (by decide))

/-- Write the state word. -/
def writeB : XProg 17 :=
  .seq (appFr 9 10 (by decide)) <| .seq (appFr 9 3 (by decide)) <| .seq (appFr 9 4 (by decide)) <|
  .seq (appFr 9 5 (by decide)) <| .seq (appFr 9 6 (by decide)) <| .seq (appFr 9 15 (by decide)) <|
  .seq (appFr 9 16 (by decide)) (appFr 9 2 (by decide))

/-- **The glue program.** -/
def tR (pwh : List Bool) : XProg 17 :=
  .seq parseB <| .seq (.ifBlank 0 skipP pushB) <|
  .seq (.ifBlank 6 skipP (.seq opB (actB pwh))) writeB

/-! ### The state word -/

/-- The input of the hash machine pending in the state `A` (`[]` if idle). -/
def hinA (pwh l : List Bool) (A : AS) : List Bool :=
  if A.act then encodeTuple [pwh, l, A.z] else []

/-- The state word without its first frame. -/
def tStR (l aux : List Bool) (A : AS) : List Bool :=
  encodeTuple [l, encodeTuple A.Q, encodeTuple A.S, opsW A.ops, aux, encodeTuple A.ri,
    encodeTuple A.ro]

/-- **The state word.** -/
def tStW (pwh l aux : List Bool) (A : AS) : List Bool :=
  encodeTuple [hinA pwh l A, l, encodeTuple A.Q, encodeTuple A.S, opsW A.ops, aux,
    encodeTuple A.ri, encodeTuple A.ro]

theorem tStW_eq (pwh l aux : List Bool) (A : AS) :
    tStW pwh l aux A = MultiTapeTM.frame (hinA pwh l A) ++ tStR l aux A := rfl

theorem encodeTuple_snoc (xs : List (List Bool)) (z : List Bool) :
    encodeTuple (xs ++ [z]) = encodeTuple xs ++ MultiTapeTM.frame z := by
  induction xs with
  | nil => simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  | cons x xs ih => simp [Prog.encodeTuple_cons, ih]

/-! ### The laws of the parts -/

/-- The branch of an operation. -/
def brP (b1 b2 : Bool) : XProg 17 :=
  if b1 then (if b2 then s1B else s0B) else (if b2 then mB else lB)

theorem hd6 (x w g l p a t o h y c b : List Bool) :
    hd (cs2 x w g l p a t o h y c b 6) = hd t := rfl

theorem tl6' (x w g l p a t o h y c b : List Bool) :
    Prog.run (.prim (.tail 6)) (cs2 x w g l p a t o h y c b) = cs2 x w g l p a t.tail o h y c b :=
  tl6

theorem hd_cons' (b : Bool) (r : List Bool) : hd (b :: r) = b := rfl

theorem cl10' (x w g l p a t o h y c b : List Bool) :
    Prog.run (.prim (.clear 10)) (cs2 x w g l p a t o h y c b) = cs2 x w g l p a t o [] y c b :=
  cl10

theorem run_opB2 (x w g l p a c b r : List Bool) (b1 b2 : Bool) :
    Prog.run (XProg.flat opB) (cs2 x w g l p a (b1 :: b2 :: r) [] [] [] c b) =
      Prog.run (XProg.flat (brP b1 b2)) (cs2 x w g l p a r [] [] [] c b) := by
  cases b1 <;> cases b2 <;>
    simp only [opB, tl6P, brP, XProg.flat, Prog.run_ifBit, Prog.run_seq, hd6, tl6', hd_cons',
      List.tail_cons, Bool.false_eq_true, ite_false, ite_true]

theorem run_opB (x w g l c b : List Bool) (o : Op) (os : List Op) (Q S Q' S' : List (List Bool))
    (z : List Bool) (hf : fetch o Q S = some (z, Q', S')) :
    Prog.run (XProg.flat opB) (cs2 x w g l (encodeTuple Q) (encodeTuple S) (opsW (o :: os))
      [] [] [] c b) = cs2 x w g l (encodeTuple Q') (encodeTuple S') (opsW os) [] [] z c b := by
  obtain ⟨b1, b2⟩ := o
  rw [opsW_cons, run_opB2]
  cases b1 <;> cases b2
  · rcases Q with _ | ⟨q1, Q⟩
    · simp [fetch] at hf
    · simp only [fetch, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl⟩ := hf
      simp only [brP, Bool.false_eq_true, ite_false, lB, Prog.encodeTuple_cons]
      rw [u4_11]; rfl
  · rcases S with _ | ⟨r1, _ | ⟨l1, S⟩⟩
    · simp [fetch] at hf
    · simp [fetch] at hf
    · simp only [fetch, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl⟩ := hf
      simp only [brP, Bool.false_eq_true, ite_false, ite_true, mB, Prog.encodeTuple_cons,
        XProg.flat, Prog.run_seq]
      rw [u5_10, u5_11, a11_10]
      rw [cl10']; rfl
  · rcases Q with _ | ⟨s1, Q⟩ <;> rcases S with _ | ⟨a1, S⟩
    · simp [fetch] at hf
    · simp [fetch] at hf
    · simp [fetch] at hf
    · simp only [fetch, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl⟩ := hf
      simp only [brP, Bool.false_eq_true, ite_false, ite_true, s0B, Prog.encodeTuple_cons,
        XProg.flat, Prog.run_seq]
      rw [u5_11]
      have := u4_11 (x := x) (w := w) (g := g) (l := l) (a := encodeTuple S) (t := opsW os)
        (o := []) (h := []) (y := [] ++ a1) (c := c) (b := b) s1 (encodeTuple Q)
      rw [this]; simp [up]
  · rcases Q with _ | ⟨s1, Q⟩ <;> rcases S with _ | ⟨a1, S⟩
    · simp [fetch] at hf
    · simp [fetch] at hf
    · simp [fetch] at hf
    · simp only [fetch, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl, rfl⟩ := hf
      simp only [brP, ite_true, s1B, Prog.encodeTuple_cons, XProg.flat, Prog.run_seq]
      have := u4_11 (x := x) (w := w) (g := g) (l := l) (a := MultiTapeTM.frame a1 ++ encodeTuple S)
        (t := opsW os) (o := []) (h := []) (y := []) (c := c) (b := b) s1 (encodeTuple Q)
      rw [this, u5_11]; simp [up]

theorem run_writeB (x w g l p a t h y c b : List Bool) :
    Prog.run (XProg.flat writeB) (cs2 x w g l p a t [] h y c b) 9 =
      encodeTuple [h, l, p, a, t, c, b, g] := by
  simp only [writeB, XProg.flat, Prog.run_seq]
  rw [af 9 10 _ (by decide) (by decide), upd9, af 9 3 _ (by decide) (by decide), upd9,
    af 9 4 _ (by decide) (by decide), upd9, af 9 5 _ (by decide) (by decide), upd9,
    af 9 6 _ (by decide) (by decide), upd9, af 9 15 _ (by decide) (by decide), upd9,
    af 9 16 _ (by decide) (by decide), upd9, af 9 2 _ (by decide) (by decide), upd9]
  simp [cs2, Prog.encodeTuple_cons, Prog.encodeTuple_nil]

theorem run_actB (pwh x w g l p a t z c b : List Bool) :
    Prog.run (XProg.flat (actB pwh)) (cs2 x w g l p a t [] [] z c b) =
      cs2 x w g l p a t [] (encodeTuple [pwh, l, z]) z c (b ++ MultiTapeTM.frame z) := by
  simp only [actB, XProg.flat, Prog.run_seq]
  rw [af 16 11 _ (by decide) (by decide), upd16, Prog.run_putW, upd10,
    af 10 3 _ (by decide) (by decide), upd10, af 10 11 _ (by decide) (by decide), upd10]
  simp [cs2, Prog.encodeTuple_cons, Prog.encodeTuple_nil]

theorem csAt0 (x w g l p a t o h y c b : List Bool) : cs2 x w g l p a t o h y c b 0 = x := rfl
theorem csAt6 (x w g l p a t o h y c b : List Bool) : cs2 x w g l p a t o h y c b 6 = t := rfl

theorem frame_append_eq_nil (v r : List Bool) : (MultiTapeTM.frame v ++ r = []) ↔ False := by
  simp [MultiTapeTM.frame]

theorem csAt0_ne (v r w g l p a t o h y c b : List Bool) :
    ¬ (cs2 (MultiTapeTM.frame v ++ r) w g l p a t o h y c b 0 = []) := by
  rw [csAt0, frame_append_eq_nil]; exact id

theorem csAt6_nil (x w g l p a o h y c b : List Bool) :
    cs2 x w g l p a (opsW []) o h y c b 6 = [] := rfl

theorem csAt6_ne (o' : Op) (os : List Op) (x w g l p a o h y c b : List Bool) :
    ¬ (cs2 x w g l p a (opsW (o' :: os)) o h y c b 6 = []) := by
  rw [csAt6]; simp [opsW]

/-- **Dispatch, record, write**: from the parsed store, the state word of `disp`. -/
theorem run_tail (pwh x w l c : List Bool) (Q S ri ro : List (List Bool)) (ops : List Op)
    (hok : ∀ o os, ops = o :: os → fetch o Q S ≠ none) :
    Prog.run (XProg.flat (.seq (.ifBlank 6 skipP (.seq opB (actB pwh))) writeB))
      (cs2 x w (encodeTuple ro) l (encodeTuple Q) (encodeTuple S) (opsW ops) [] [] [] c
        (encodeTuple ri)) 9 = tStW pwh l c (disp Q S ops ri ro) := by
  simp only [XProg.flat, Prog.run_seq]
  rcases ops with _ | ⟨o, os⟩
  · rw [Prog.run_ifBlank (6 : Fin 17), if_pos (csAt6_nil _ _ _ _ _ _ _ _ _ _ _), cs_skip,
      run_writeB]
    simp [tStW, disp, hinA, opsW, Prog.encodeTuple_nil]
  · rw [Prog.run_ifBlank (6 : Fin 17), if_neg (csAt6_ne _ _ _ _ _ _ _ _ _ _ _ _ _), Prog.run_seq]
    obtain ⟨⟨z, Q', S'⟩, hf⟩ := Option.ne_none_iff_exists'.mp (hok o os rfl)
    rw [run_opB _ _ _ _ _ _ o os Q S Q' S' z hf, run_actB, run_writeB]
    simp [tStW, disp, hf, hinA, encodeTuple_snoc]

/-- **The first round**: on `frame w ++ encodeTuple [Λ, ⟨Q⟩, ⟨S⟩, opsW ops, aux]`. -/
theorem run_tR_init (pwh w l aux : List Bool) (Q S : List (List Bool)) (ops : List Op)
    (hok : ∀ o os, ops = o :: os → fetch o Q S ≠ none) :
    Prog.run (XProg.flat (tR pwh)) (inputStore 0 (MultiTapeTM.frame w ++
      encodeTuple [l, encodeTuple Q, encodeTuple S, opsW ops, aux])) 9 =
      tStW pwh l aux (disp Q S ops [] []) := by
  simp only [tR, XProg.flat, Prog.run_seq, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  rw [inputStore_eq]
  simp only [parseB, XProg.flat, Prog.run_seq]
  rw [cs_unfr01, cs_unfr03, cs_unfr04, cs_unfr05, cs_unfr06, u0_15]
  simp only [List.nil_append]
  rw [Prog.run_ifBlank (0 : Fin 17), if_pos (csAt0 [] _ _ _ _ _ _ _ _ _ _ _), cs_skip]
  have := run_tail pwh [] w l aux Q S [] [] ops hok
  simp only [XProg.flat, Prog.run_seq, Prog.encodeTuple_nil] at this
  exact this

/-- **A later round**: on `frame (frame y) ++ tStR Λ aux A` (the hash output `frame y`), the state
word of `disp Q (y :: S) ops ri (ro ++ [y])`. -/
theorem run_tR_step (pwh y l aux : List Bool) (A : AS)
    (hok : ∀ o os, A.ops = o :: os → fetch o A.Q (y :: A.S) ≠ none) :
    Prog.run (XProg.flat (tR pwh)) (inputStore 0 (MultiTapeTM.frame (MultiTapeTM.frame y) ++
      tStR l aux A)) 9 = tStW pwh l aux (disp A.Q (y :: A.S) A.ops A.ri (A.ro ++ [y])) := by
  simp only [tR, tStR, XProg.flat, Prog.run_seq, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  rw [inputStore_eq]
  simp only [parseB, XProg.flat, Prog.run_seq]
  rw [cs_unfr01, cs_unfr03, cs_unfr04, cs_unfr05, cs_unfr06, u0_15]
  simp only [List.nil_append]
  rw [Prog.run_ifBlank (0 : Fin 17), if_neg (csAt0_ne _ _ _ _ _ _ _ _ _ _ _ _ _)]
  simp only [pushB, XProg.flat, Prog.run_seq]
  rw [u0_16, cs_unfr02]
  rw [a2_1, a1_5]
  simp only [Prog.run_prim, Prim.apply]
  rw [upd5]
  simp only [List.nil_append]
  have := run_tail pwh [] (MultiTapeTM.frame y ++ encodeTuple A.S) l aux A.Q (y :: A.S) A.ri
    (A.ro ++ [y]) A.ops hok
  simp only [XProg.flat, Prog.run_seq, encodeTuple_snoc, Prog.encodeTuple_cons] at this
  rw [← this]; rfl

/-! ### The final program -/

/-- **The final program**: from the state word, `encodeTuple [aux, ⟨S⟩, ⟨ri⟩, ⟨ro⟩]`. -/
def tQ : XProg 17 :=
  .seq parseB <| .seq (unfrX 0 16 (by decide)) <| .seq (unfrX 0 2 (by decide)) <|
  .seq (appFr 9 15 (by decide)) <| .seq (appFr 9 5 (by decide)) <|
  .seq (appFr 9 16 (by decide)) (appFr 9 2 (by decide))

theorem run_tQ (pwh l aux : List Bool) (A : AS) :
    Prog.run (XProg.flat tQ) (inputStore 0 (tStW pwh l aux A)) 9 =
      encodeTuple [aux, encodeTuple A.S, encodeTuple A.ri, encodeTuple A.ro] := by
  simp only [tQ, tStW, XProg.flat, Prog.run_seq, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  rw [inputStore_eq]
  simp only [parseB, XProg.flat, Prog.run_seq]
  rw [cs_unfr01, cs_unfr03, cs_unfr04, cs_unfr05, cs_unfr06, u0_15, u0_16, cs_unfr02]
  simp only [List.nil_append]
  rw [af 9 15 _ (by decide) (by decide), upd9, af 9 5 _ (by decide) (by decide), upd9,
    af 9 16 _ (by decide) (by decide), upd9, af 9 2 _ (by decide) (by decide), upd9]
  simp [cs2, Prog.encodeTuple_cons, Prog.encodeTuple_nil]

/-! ### Well-formedness, coin-freeness, clocks -/

theorem wf_tR (pwh : List Bool) : (tR pwh).WF := by
  simp [XProg.WF, tR, parseB, pushB, opB, actB, writeB, lB, mB, s0B, s1B, tl6P, skipP, appR,
    unfrX, appFr, Prog.WF, Prog.wf_unfrP, Prog.wf_frP, MLoop.wf_appP, Prog.wf_putW]

theorem wf_tQ : tQ.WF := by
  simp [XProg.WF, tQ, parseB, unfrX, appFr, Prog.WF, Prog.wf_unfrP, Prog.wf_frP, MLoop.wf_appP]

theorem coinFree_tR (pwh : List Bool) : (tR pwh).CoinFree := by
  have h5 := Prog.coinFree_putW (10 : Fin 17) (MultiTapeTM.frame pwh)
  have h8 := Prog.coinFree_unfrP
  have h9 := Prog.coinFree_frP
  have h10 := MLoop.coinFree_appP
  simp only [Prog.CoinFree] at h5 h8 h9 h10
  simp [XProg.CoinFree, tR, parseB, pushB, opB, actB, writeB, lB, mB, s0B, s1B, tl6P, skipP, appR,
    unfrX, appFr, XProg.coinFreeB, Prog.coinFreeB, h5, h8, h9, h10]

theorem coinFree_tQ : tQ.CoinFree := by
  have h8 := Prog.coinFree_unfrP
  have h9 := Prog.coinFree_frP
  have h10 := MLoop.coinFree_appP
  simp only [Prog.CoinFree] at h8 h9 h10
  simp [XProg.CoinFree, tQ, parseB, unfrX, appFr, XProg.coinFreeB, Prog.coinFreeB, h8, h9, h10]

theorem p2_appR (r a : Fin 17) (h : Function.Injective (eA r a)) : P2 (appR r a h) 44 2 :=
  P2.frame _ p2_appP (by norm_num)

theorem p2_tR (pwh : List Bool) : ∃ A B, P2 (tR pwh) A B := by
  obtain ⟨A, B, hA⟩ := p2_appFr
  have hU := p2_unfrX
  obtain ⟨_, _, f2⟩ := p2_lf (Prog.putW 10 (MultiTapeTM.frame pwh)) (Prog.loopFree_putW _ _)
  have hP := (hU 0 1 (by decide)).seq ((hU 0 3 (by decide)).seq ((hU 0 4 (by decide)).seq
    ((hU 0 5 (by decide)).seq ((hU 0 6 (by decide)).seq (hU 0 15 (by decide))))))
  have hPu := (hU 0 16 (by decide)).seq ((hU 0 2 (by decide)).seq ((p2_appR 2 1 (by decide)).seq
    ((p2_appR 1 5 (by decide)).seq (p2_prim (.copy 5 1)))))
  have hT := p2_prim (k := 17) (.tail 6)
  have hL := hU 4 11 (by decide)
  have hM := (hU 5 10 (by decide)).seq ((hU 5 11 (by decide)).seq ((p2_appR 11 10 (by decide)).seq
    (p2_prim (.clear 10))))
  have hS0 := (hU 5 11 (by decide)).seq (hU 4 11 (by decide))
  have hS1 := (hU 4 11 (by decide)).seq (hU 5 11 (by decide))
  have hO := P2.ifBit (i := 6) (hT.seq (P2.ifBit (i := 6) (hT.seq hS1) (hT.seq hS0)))
    (hT.seq (P2.ifBit (i := 6) (hT.seq hM) (hT.seq hL)))
  have hAc := (hA 16 11 (by decide)).seq (f2.seq ((hA 10 3 (by decide)).seq (hA 10 11 (by decide))))
  have hW := (hA 9 10 (by decide)).seq ((hA 9 3 (by decide)).seq ((hA 9 4 (by decide)).seq
    ((hA 9 5 (by decide)).seq ((hA 9 6 (by decide)).seq ((hA 9 15 (by decide)).seq
    ((hA 9 16 (by decide)).seq (hA 9 2 (by decide))))))))
  have hK := p2_prim (k := 17) (.copy 0 0)
  exact ⟨_, _, hP.seq ((P2.ifBlank (i := 0) hK hPu).seq
    ((P2.ifBlank (i := 6) hK (hO.seq hAc)).seq hW))⟩

theorem p2_tQ : ∃ A B, P2 tQ A B := by
  obtain ⟨A, B, hA⟩ := p2_appFr
  have hU := p2_unfrX
  have hP := (hU 0 1 (by decide)).seq ((hU 0 3 (by decide)).seq ((hU 0 4 (by decide)).seq
    ((hU 0 5 (by decide)).seq ((hU 0 6 (by decide)).seq (hU 0 15 (by decide))))))
  exact ⟨_, _, hP.seq ((hU 0 16 (by decide)).seq ((hU 0 2 (by decide)).seq
    ((hA 9 15 (by decide)).seq ((hA 9 5 (by decide)).seq ((hA 9 16 (by decide)).seq
    (hA 9 2 (by decide)))))))⟩

end Foundations.MerkleTree.MTL
