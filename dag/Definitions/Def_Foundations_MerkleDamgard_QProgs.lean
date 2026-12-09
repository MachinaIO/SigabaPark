import Definitions.Def_Foundations_MerkleDamgard_LoopMachines

/-!
# Tape programs for the explicit post-processing of Theorem 8.3

Boneh–Shoup (v0.6), Theorem 8.3 (p. 297): the collision finder `B` for the compression function
re-hashes the two messages `M, M'` found by `A` and scans the two chains backwards for the first
pair of distinct compression inputs. This file provides the three tape programs (on the `17`
tapes of the Merkle–Damgård glue, `Def_Foundations_MerkleDamgard_LoopProgs`, whose canonical
stores `cs2` and atomic operations are reused) of the explicit post-processing machine
(`Def_Foundations_MerkleDamgard_QMachines`):

* `rdProg` (**reorder**): `frame (encodeTuple [P, P']) ++ frame Λ ↦ encodeTuple [Λ, Λ, P, P']`
  (`run_rdProg`): the initial state word of the loop, whose first frame is consumed by the
  (ignored) hash call of the first round;
* `cgProg` (**the glue of the two chains**): the state word between rounds is
  `encodeTuple [u, Λ, P, P', a, t, c, r]` (`stW8`): next hash input, system parameter, the
  remaining padded first message, the padded second message, the flag, the chaining value, the
  record `c` of the current chain (its compression inputs, the last one first) and the record `r`
  of the first chain. A round takes the hash output as the new chaining value (if the flag is
  set); when the first message is exhausted it **switches** (`sw`: `P := P'`, `P' := []`,
  `t := IV`, `r := c`, `c := []`); then it cuts the next block and prepares the hash input
  `t ‖ block`, **prepending** it to `c` (`advW2`). The rounds: `run_cg_init`, `run_cg_act`,
  `run_cg_idle`.
* `scProg` (**the backward scan**): from the final state word, compare `r` and `c` in blocks of
  `m = n + ℓ` bits and output `encodeTuple [x, y]` at the first pair of distinct blocks, or `[]`
  (`scanF`, `run_scProg`; `scanF_flatten`: this is `firstDiff` of the block lists).

All three are coin-free, well formed and have quadratic clocks (`P2`, `p2_rdProg`, `p2_cgProg`,
`p2_scProg`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.MerkleDamgard.MDQ

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.MerkleDamgard.MDL

/-! ### Moving bits between tapes -/

/-- Move the first `m` bits of tape `a` to the end of tape `b`. -/
def moveT (a b : Fin 17) : ℕ → Prog 17
  | 0 => .prim (.copy b b)
  | m + 1 => .seq (.seq (.prim (.snocHead b a)) (.prim (.tail a))) (moveT a b m)

theorem run_moveT (a b : Fin 17) (hab : a ≠ b) : ∀ (m : ℕ) (s : St), Prog.run (moveT a b m) s =
    Function.update (Function.update s b (s b ++ (s a).take m)) a ((s a).drop m)
  | 0, s => by
    funext t; simp [moveT, Prog.run_prim, Prim.apply, Function.update_apply]
    split_ifs <;> simp_all
  | m + 1, s => by
    rw [moveT, Prog.run_seq, run_moveT a b hab m, Prog.run_seq, Prog.run_prim, Prog.run_prim]
    have hba : b ≠ a := Ne.symm hab
    funext t
    cases h : s a with
    | nil => simp [Prim.apply, Function.update_apply, h, hab, hba]; split_ifs <;> simp_all
    | cons c w =>
      simp [Prim.apply, Function.update_apply, h, List.take_succ_cons, hab, hba]
      split_ifs <;> simp_all

theorem loopFree_moveT (a b : Fin 17) : ∀ m, (moveT a b m).LoopFree
  | 0 => trivial
  | m + 1 => ⟨⟨trivial, trivial⟩, loopFree_moveT a b m⟩

theorem coinFree_moveT (a b : Fin 17) : ∀ m, (moveT a b m).CoinFree
  | 0 => rfl
  | m + 1 => by
    simp only [Prog.CoinFree, moveT, Prog.coinFreeB, Bool.and_eq_true]
    exact ⟨⟨trivial, trivial⟩, coinFree_moveT a b m⟩

theorem wf_moveT (a b : Fin 17) : ∀ m, (moveT a b m).WF
  | 0 => trivial
  | m + 1 => ⟨⟨trivial, trivial⟩, wf_moveT a b m⟩

/-! ### More canonical-store lemmas -/

section CS
variable (x w g l p a t o h y c b : List Bool)

theorem cs_unfr015 (v r : List Bool) :
    Prog.run (XProg.flat (unfrX 0 15 (by decide)))
      (cs2 (MultiTapeTM.frame v ++ r) w g l p a t o h y c b) = cs2 r w g l p a t o h y (c ++ v) b := by
  rw [run_unfrX 0 15 _ _ v r rfl rfl, upd0, upd15, upd7]; rfl

theorem cs_unfr016 (v r : List Bool) :
    Prog.run (XProg.flat (unfrX 0 16 (by decide)))
      (cs2 (MultiTapeTM.frame v ++ r) w g l p a t o h y c b) = cs2 r w g l p a t o h y c (b ++ v) := by
  rw [run_unfrX 0 16 _ _ v r rfl rfl, upd0, upd16, upd7]; rfl

theorem cs_unfr14 (v r : List Bool) :
    Prog.run (XProg.flat (unfrX 1 4 (by decide)))
      (cs2 x (MultiTapeTM.frame v ++ r) g l p a t o h y c b) = cs2 x r g l (p ++ v) a t o h y c b := by
  rw [run_unfrX 1 4 _ _ v r rfl rfl, upd1, upd4, upd7]; rfl

theorem cs_unfr115 (v r : List Bool) :
    Prog.run (XProg.flat (unfrX 1 15 (by decide)))
      (cs2 x (MultiTapeTM.frame v ++ r) g l p a t o h y c b) = cs2 x r g l p a t o h y (c ++ v) b := by
  rw [run_unfrX 1 15 _ _ v r rfl rfl, upd1, upd15, upd7]; rfl

theorem cs_unfr03' (v r : List Bool) :
    Prog.run (XProg.flat (unfrX 0 3 (by decide)))
      (cs2 (MultiTapeTM.frame v ++ r) w g l p a t o h y c b) = cs2 r w g (l ++ v) p a t o h y c b :=
  cs_unfr03 w g l p a t o h y c b v r

theorem cs_moveT410 (m : ℕ) : Prog.run (moveT 4 10 m) (cs2 x w g l p a t o h y c b) =
    cs2 x w g l (p.drop m) a t o (h ++ p.take m) y c b := by
  rw [run_moveT 4 10 (by decide), upd10, upd4]; rfl

theorem cs_moveT311 (m : ℕ) : Prog.run (moveT 3 11 m) (cs2 x w g l p a t o h y c b) =
    cs2 x w g (l.drop m) p a t o h (y ++ l.take m) c b := by
  rw [run_moveT 3 11 (by decide), upd11, upd3]; rfl

theorem cs_moveT411 (m : ℕ) : Prog.run (moveT 4 11 m) (cs2 x w g l p a t o h y c b) =
    cs2 x w g l (p.drop m) a t o h (y ++ p.take m) c b := by
  rw [run_moveT 4 11 (by decide), upd11, upd4]; rfl

theorem cs_eq : Prog.run (.prim (.eq 10 11 5)) (cs2 x w g l p a t o h y c b) =
    cs2 x w g l p [decide (h = y)] t o h y c b := by
  rw [Prog.run_prim, Prim.apply, upd5]; rfl

theorem cs_clear10 : Prog.run (.prim (.clear 10)) (cs2 x w g l p a t o h y c b) =
    cs2 x w g l p a t o [] y c b := by
  rw [Prog.run_prim, Prim.apply, upd10]

theorem cs_clear11 : Prog.run (.prim (.clear 11)) (cs2 x w g l p a t o h y c b) =
    cs2 x w g l p a t o h [] c b := by
  rw [Prog.run_prim, Prim.apply, upd11]

theorem cs_skip : Prog.run (.prim (.copy 0 0)) (cs2 x w g l p a t o h y c b) =
    cs2 x w g l p a t o h y c b := by
  rw [Prog.run_prim, Prim.apply]; simp

end CS

theorem cs_prep (x w g l p a t o h y c b : List Bool) :
    Prog.run (.prim (.copy 2 10)) (Prog.run (Prog.map (eA 10 2) MLoop.appP)
      (Prog.run (.prim (.copy 10 11)) (cs2 x w g l p a t o h y c b))) =
      cs2 x w (y ++ g) l p a t o (y ++ g) y c b := by
  rw [show Prog.run (.prim (.copy 10 11)) (cs2 x w g l p a t o h y c b) = cs2 x w g l p a t o y y c b
    by rw [Prog.run_prim, Prim.apply, upd10]; rfl, MLoop.run_map_appP (by decide), Prog.run_prim,
    Prim.apply]
  funext i; fin_cases i <;> rfl

/-- The no-op. -/
def skipX : XProg 17 := .prog (.prim (.copy 0 0))

/-! ### The reorder -/

/-- **The reorder**: `frame (encodeTuple [P, P']) ++ frame Λ ↦ encodeTuple [Λ, Λ, P, P']`. -/
def rdProg : XProg 17 :=
  .seq (unfrX 0 1 (by decide)) <| .seq (unfrX 0 3 (by decide)) <|
  .seq (unfrX 1 4 (by decide)) <| .seq (unfrX 1 15 (by decide)) <|
  .seq (appFr 9 3 (by decide)) <| .seq (appFr 9 3 (by decide)) <|
  .seq (appFr 9 4 (by decide)) (appFr 9 15 (by decide))

theorem run_rdProg (P P' l : List Bool) :
    Prog.run (XProg.flat rdProg)
      (inputStore 0 (MultiTapeTM.frame (encodeTuple [P, P']) ++ MultiTapeTM.frame l)) 9 =
      encodeTuple [l, l, P, P'] := by
  simp only [rdProg, XProg.flat, Prog.run_seq]
  rw [inputStore_eq, cs_unfr01, show MultiTapeTM.frame l = MultiTapeTM.frame l ++ [] by simp,
    cs_unfr03, show encodeTuple [P, P'] = MultiTapeTM.frame P ++ (MultiTapeTM.frame P' ++ []) by
      simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil], List.nil_append, cs_unfr14, cs_unfr115,
    cs_appFr 9 3 _ (by decide) (by decide), upd9, cs_appFr 9 3 _ (by decide) (by decide), upd9,
    cs_appFr 9 4 _ (by decide) (by decide), upd9, cs_appFr 9 15 _ (by decide) (by decide), upd9]
  simp [cs2, Prog.encodeTuple_cons, Prog.encodeTuple_nil]

theorem wf_rdProg : rdProg.WF :=
  ⟨wf_unfrX .., wf_unfrX .., wf_unfrX .., wf_unfrX .., wf_appFr .., wf_appFr .., wf_appFr ..,
    wf_appFr ..⟩

theorem coinFree_rdProg : rdProg.CoinFree := rfl

theorem p2_rdProg : ∃ A B, P2 rdProg A B := by
  obtain ⟨A, B, hA⟩ := p2_appFr
  have hU := p2_unfrX
  exact ⟨_, _, (hU 0 1 (by decide)).seq ((hU 0 3 (by decide)).seq ((hU 1 4 (by decide)).seq
    ((hU 1 15 (by decide)).seq ((hA 9 3 (by decide)).seq ((hA 9 3 (by decide)).seq
    ((hA 9 4 (by decide)).seq (hA 9 15 (by decide))))))))⟩

/-! ### The glue of the two chains -/

/-- The abstract state of the loop: the remaining padded first message `P`, the padded second
message `P'`, the chaining value `t`, the record `c` of the current chain and the record `r` of the
first chain. -/
structure QS where
  P : List Bool
  P' : List Bool
  t : List Bool
  c : List Bool
  r : List Bool

section Glue

variable (q : Params) (pwh : List Bool)

/-- The state word `encodeTuple [u, Λ, P, P', a, t, c, r]`. -/
def stW8 (u l p p' a t c r : List Bool) : List Bool := encodeTuple [u, l, p, p', a, t, c, r]

/-- **The switch**: when the first message is exhausted and the second is not yet started, start
the second chain (`t := IV`) and keep the record of the first one. -/
def sw (σ : QS) : QS := if σ.P = [] ∧ σ.P' ≠ [] then ⟨σ.P', [], q.iv, [], σ.c⟩ else σ

/-- The next compression input `t ‖ block`. -/
def xIn (σ : QS) : List Bool := σ.t ++ σ.P.take q.blockLen

/-- The advance without the switch. -/
def advA (l : List Bool) (σ : QS) : List Bool :=
  if σ.P = [] then stW8 [] l σ.P σ.P' [false] σ.t σ.c σ.r
  else stW8 (hin pwh l (xIn q σ)) l (σ.P.drop q.blockLen) σ.P' [true] σ.t (xIn q σ ++ σ.c) σ.r

/-- **The state word after a round**: switch, then advance. -/
def advW2 (l : List Bool) (σ : QS) : List Bool := advA q pwh l (sw q σ)

/-- The switch program. -/
def doSw : XProg 17 :=
  .prog (.seq (.prim (.copy 4 15)) (.seq (.prim (.clear 15)) (.seq (Prog.putW 6 q.iv)
    (.seq (.prim (.copy 16 2)) (.prim (.clear 2))))))

def swB : XProg 17 := .ifBlank 4 (.ifBlank 15 skipX (doSw q)) skipX

/-- The idle branch. -/
def idleB : XProg 17 :=
  .seq (.prog (apW 9 [false])) <| .seq (appFr 9 3 (by decide)) <| .seq (appFr 9 4 (by decide)) <|
  .seq (appFr 9 15 (by decide)) <| .seq (.prog (apW 9 [true, false, false])) <|
  .seq (appFr 9 6 (by decide)) <| .seq (appFr 9 2 (by decide)) (appFr 9 16 (by decide))

/-- The active branch: the input `x = t ‖ block` on tape `11`, the hash input on tape `10`, the
record `c := x ++ c`. -/
def fullB2 : XProg 17 :=
  .seq (.prog (.prim (.copy 11 6))) <| .seq (.prog (moveT 4 11 q.blockLen)) <|
  .seq (.prog (Prog.putW 10 (MultiTapeTM.frame pwh))) <| .seq (appFr 10 3 (by decide)) <|
  .seq (appFr 10 11 (by decide)) <| .seq (appFr 9 10 (by decide)) <|
  .seq (.prog (.prim (.copy 10 11))) <| .seq (.frame ⟨eA 10 2, by decide⟩ (.prog MLoop.appP)) <|
  .seq (.prog (.prim (.copy 2 10))) <|
  .seq (appFr 9 3 (by decide)) <| .seq (appFr 9 4 (by decide)) <| .seq (appFr 9 15 (by decide)) <|
  .seq (.prog (apW 9 [true, true, false])) <| .seq (appFr 9 6 (by decide)) <|
  .seq (appFr 9 2 (by decide)) (appFr 9 16 (by decide))

def advB2 : XProg 17 := .ifBlank 4 idleB (fullB2 q pwh)

/-- Parse `w`, `Λ`, `P`, `P'`. -/
def parse5 : XProg 17 :=
  .seq (unfrX 0 1 (by decide)) <| .seq (unfrX 0 3 (by decide)) <|
  .seq (unfrX 0 4 (by decide)) (unfrX 0 15 (by decide))

/-- The first round: `t := IV`. -/
def initB2 : XProg 17 := .prog (Prog.putW 6 q.iv)

/-- The later rounds: the flag, the chaining value (the hash output if the flag is set), the two
records. -/
def restB2 : XProg 17 :=
  .seq (unfrX 0 5 (by decide)) <|
  .seq (.ifBit 5 (.seq (unfrX 1 6 (by decide)) (unfrX 0 1 (by decide))) (unfrX 0 6 (by decide))) <|
  .seq (unfrX 0 2 (by decide)) (unfrX 0 16 (by decide))

/-- **The glue program of the two chains.** -/
def cgProg : XProg 17 :=
  .seq parse5 (.seq (.ifBlank 0 (initB2 q) restB2) (.seq (swB q) (advB2 q pwh)))

theorem run_swB (x w l a : List Bool) (σ : QS) :
    Prog.run (XProg.flat (swB q)) (cs2 x w σ.c l σ.P a σ.t [] [] [] σ.P' σ.r) =
      cs2 x w (sw q σ).c l (sw q σ).P a (sw q σ).t [] [] [] (sw q σ).P' (sw q σ).r := by
  simp only [swB, XProg.flat, Prog.run_ifBlank, skipX]
  by_cases hP : σ.P = []
  · rw [if_pos (show cs2 x w σ.c l σ.P a σ.t [] [] [] σ.P' σ.r 4 = [] from hP)]
    by_cases hP' : σ.P' = []
    · rw [if_pos (show cs2 x w σ.c l σ.P a σ.t [] [] [] σ.P' σ.r 15 = [] from hP'), cs_skip,
        sw, if_neg (by simp [hP'])]
    · rw [if_neg (show cs2 x w σ.c l σ.P a σ.t [] [] [] σ.P' σ.r 15 ≠ [] from hP'), sw,
        if_pos ⟨hP, hP'⟩]
      simp only [doSw, XProg.flat, Prog.run_seq, Prog.run_prim, Prim.apply, Prog.run_putW]
      rw [upd4, upd15, upd6, upd16, upd2]
      rfl
  · rw [if_neg (show cs2 x w σ.c l σ.P a σ.t [] [] [] σ.P' σ.r 4 ≠ [] from hP), cs_skip, sw,
      if_neg (by simp [hP])]

theorem run_advB2 (x w l a : List Bool) (σ : QS) :
    Prog.run (XProg.flat (advB2 q pwh)) (cs2 x w σ.c l σ.P a σ.t [] [] [] σ.P' σ.r) 9 =
      advA q pwh l σ := by
  simp only [advB2, XProg.flat, Prog.run_ifBlank]
  by_cases hp : σ.P = []
  · rw [if_pos (show cs2 x w σ.c l σ.P a σ.t [] [] [] σ.P' σ.r 4 = [] from hp), advA, if_pos hp]
    simp only [idleB, XProg.flat, Prog.run_seq]
    rw [cs_apW9, cs_appFr 9 3 _ (by decide) (by decide), upd9,
      cs_appFr 9 4 _ (by decide) (by decide), upd9, cs_appFr 9 15 _ (by decide) (by decide), upd9,
      cs_apW9, cs_appFr 9 6 _ (by decide) (by decide), upd9,
      cs_appFr 9 2 _ (by decide) (by decide), upd9, cs_appFr 9 16 _ (by decide) (by decide), upd9]
    simp [cs2, stW8, Prog.encodeTuple_cons, Prog.encodeTuple_nil, MultiTapeTM.frame]
  · rw [if_neg (show cs2 x w σ.c l σ.P a σ.t [] [] [] σ.P' σ.r 4 ≠ [] from hp), advA, if_neg hp]
    simp only [fullB2, XProg.flat, Prog.run_seq, Function.Embedding.coeFn_mk]
    rw [show Prog.run (.prim (.copy 11 6)) (cs2 x w σ.c l σ.P a σ.t [] [] [] σ.P' σ.r) =
        cs2 x w σ.c l σ.P a σ.t [] [] σ.t σ.P' σ.r from cs_copy116 .., cs_moveT411, cs_putW10,
      cs_appFr 10 3 _ (by decide) (by decide), upd10, cs_appFr 10 11 _ (by decide) (by decide),
      upd10, cs_appFr 9 10 _ (by decide) (by decide), upd9]
    rw [cs_prep]
    rw [cs_appFr 9 3 _ (by decide) (by decide), upd9, cs_appFr 9 4 _ (by decide) (by decide), upd9,
      cs_appFr 9 15 _ (by decide) (by decide), upd9, cs_apW9,
      cs_appFr 9 6 _ (by decide) (by decide), upd9,
      cs_appFr 9 2 _ (by decide) (by decide), upd9, cs_appFr 9 16 _ (by decide) (by decide), upd9]
    simp [cs2, stW8, hin, xIn, Prog.encodeTuple_cons, Prog.encodeTuple_nil, MultiTapeTM.frame]

theorem run_parse5 (w l p p' r : List Bool) :
    Prog.run (XProg.flat parse5) (inputStore 0 (MultiTapeTM.frame w ++
      (MultiTapeTM.frame l ++ (MultiTapeTM.frame p ++ (MultiTapeTM.frame p' ++ r))))) =
      cs2 r w [] l p [] [] [] [] [] p' [] := by
  simp only [parse5, XProg.flat, Prog.run_seq]
  rw [inputStore_eq, cs_unfr01, cs_unfr03, cs_unfr04, cs_unfr015]
  simp

/-- The advance from a parsed store. -/
theorem run_adv (x w l a : List Bool) (σ : QS) :
    Prog.run (XProg.flat (advB2 q pwh)) (Prog.run (XProg.flat (swB q))
      (cs2 x w σ.c l σ.P a σ.t [] [] [] σ.P' σ.r)) 9 = advW2 q pwh l σ := by
  rw [run_swB, run_advB2]; rfl

/-- **The first round** (on `frame w ++ encodeTuple [Λ, P, P']`). -/
theorem run_cg_init (w l P P' : List Bool) :
    Prog.run (XProg.flat (cgProg q pwh))
      (inputStore 0 (MultiTapeTM.frame w ++ encodeTuple [l, P, P'])) 9 =
      advW2 q pwh l ⟨P, P', q.iv, [], []⟩ := by
  simp only [cgProg, XProg.flat, Prog.run_seq, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  rw [run_parse5, Prog.run_ifBlank,
    if_pos (show cs2 [] w [] l P [] [] [] [] [] P' [] 0 = [] from rfl)]
  simp only [initB2, XProg.flat]
  rw [Prog.run_putW, upd6]
  exact run_adv q pwh [] w l [] ⟨P, P', q.iv, [], []⟩

/-- **An active round** (the hash output is `frame t'`). -/
theorem run_cg_act (t' l P P' t c r : List Bool) :
    Prog.run (XProg.flat (cgProg q pwh))
      (inputStore 0 (MultiTapeTM.frame (MultiTapeTM.frame t') ++
        encodeTuple [l, P, P', [true], t, c, r])) 9 = advW2 q pwh l ⟨P, P', t', c, r⟩ := by
  simp only [cgProg, XProg.flat, Prog.run_seq, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  rw [run_parse5, Prog.run_ifBlank, if_neg (by simp [cs2, MultiTapeTM.frame])]
  simp only [restB2, XProg.flat, Prog.run_seq, Prog.run_ifBit]
  rw [cs_unfr05, if_pos (show hd (cs2 _ _ _ _ _ ([] ++ [true]) _ _ _ _ _ _ 5) = true from rfl),
    show MultiTapeTM.frame t' = MultiTapeTM.frame t' ++ [] by simp, cs_unfr16, cs_unfr01, cs_unfr02, cs_unfr016]
  simpa using run_adv q pwh [] t l [true] ⟨P, P', t', c, r⟩

/-- **An idle round.** -/
theorem run_cg_idle (w l P P' t c r : List Bool) :
    Prog.run (XProg.flat (cgProg q pwh))
      (inputStore 0 (MultiTapeTM.frame w ++ encodeTuple [l, P, P', [false], t, c, r])) 9 =
      advW2 q pwh l ⟨P, P', t, c, r⟩ := by
  simp only [cgProg, XProg.flat, Prog.run_seq, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  rw [run_parse5, Prog.run_ifBlank, if_neg (by simp [cs2, MultiTapeTM.frame])]
  simp only [restB2, XProg.flat, Prog.run_seq, Prog.run_ifBit]
  rw [cs_unfr05, if_neg (by simp [hd, cs2]), cs_unfr06, cs_unfr02, cs_unfr016]
  simpa using run_adv q pwh [] w l [false] ⟨P, P', t, c, r⟩

theorem wf_cgProg : (cgProg q pwh).WF :=
  ⟨⟨wf_unfrX .., wf_unfrX .., wf_unfrX .., wf_unfrX ..⟩,
    ⟨Prog.wf_putW _ _, wf_unfrX .., ⟨⟨wf_unfrX .., wf_unfrX ..⟩, wf_unfrX ..⟩, wf_unfrX .., wf_unfrX ..⟩,
    ⟨⟨trivial, ⟨trivial, trivial, Prog.wf_putW _ _, trivial, trivial⟩⟩, trivial⟩,
      ⟨wf_apW _ _, wf_appFr .., wf_appFr .., wf_appFr .., wf_apW _ _, wf_appFr .., wf_appFr ..,
        wf_appFr ..⟩,
      ⟨trivial, wf_moveT _ _ _, Prog.wf_putW _ _, wf_appFr .., wf_appFr .., wf_appFr .., trivial,
        MLoop.wf_appP, trivial, wf_appFr .., wf_appFr .., wf_appFr .., wf_apW _ _, wf_appFr ..,
        wf_appFr .., wf_appFr ..⟩⟩

theorem coinFree_cgProg : (cgProg q pwh).CoinFree := by
  have h1 := coinFree_apW 9 [false]
  have h2 := coinFree_apW 9 [true, false, false]
  have h3 := coinFree_apW 9 [true, true, false]
  have h4 := coinFree_moveT 4 11 q.blockLen
  have h5 := Prog.coinFree_putW (10 : Fin 17) (MultiTapeTM.frame pwh)
  have h6 := Prog.coinFree_putW (6 : Fin 17) q.iv
  simp only [Prog.CoinFree] at h1 h2 h3 h4 h5 h6
  have h8 := Prog.coinFree_unfrP
  have h9 := Prog.coinFree_frP
  have h10 := MLoop.coinFree_appP
  simp only [Prog.CoinFree] at h8 h9 h10
  simp [XProg.CoinFree, cgProg, parse5, initB2, restB2, swB, doSw, skipX, advB2, idleB, fullB2,
    unfrX, appFr, XProg.coinFreeB, Prog.coinFreeB, h1, h2, h3, h4, h5, h6, h8, h9, h10]

theorem p2_cgProg : ∃ A B, P2 (cgProg q pwh) A B := by
  obtain ⟨A, B, hA⟩ := p2_appFr
  have hU := p2_unfrX
  obtain ⟨_, _, i1⟩ := p2_lf (Prog.putW 6 q.iv) (Prog.loopFree_putW _ _)
  obtain ⟨_, _, d1⟩ := p2_lf (.seq (.prim (.copy 4 15)) (.seq (.prim (.clear 15))
    (.seq (Prog.putW 6 q.iv) (.seq (.prim (.copy 16 2)) (.prim (.clear 2))))))
    ⟨trivial, trivial, Prog.loopFree_putW _ _, trivial, trivial⟩
  obtain ⟨_, _, e1⟩ := p2_lf (apW 9 [false]) (loopFree_apW _ _)
  obtain ⟨_, _, e2⟩ := p2_lf (apW 9 [true, false, false]) (loopFree_apW _ _)
  obtain ⟨_, _, e3⟩ := p2_lf (apW 9 [true, true, false]) (loopFree_apW _ _)
  obtain ⟨_, _, f1⟩ := p2_lf (moveT 4 11 q.blockLen) (loopFree_moveT _ _ _)
  obtain ⟨_, _, f2⟩ := p2_lf (Prog.putW 10 (MultiTapeTM.frame pwh)) (Prog.loopFree_putW _ _)
  have hS : P2 skipX 7 2 := p2_prim _
  have hP := (hU 0 1 (by decide)).seq ((hU 0 3 (by decide)).seq ((hU 0 4 (by decide)).seq
    (hU 0 15 (by decide))))
  have hR := (hU 0 5 (by decide)).seq ((P2.ifBit (i := 5) ((hU 1 6 (by decide)).seq
    (hU 0 1 (by decide))) (hU 0 6 (by decide))).seq ((hU 0 2 (by decide)).seq
    (hU 0 16 (by decide))))
  have hW := P2.ifBlank (i := 4) (P2.ifBlank (i := 15) hS d1) hS
  have hE := e1.seq ((hA 9 3 (by decide)).seq ((hA 9 4 (by decide)).seq ((hA 9 15 (by decide)).seq
    (e2.seq ((hA 9 6 (by decide)).seq ((hA 9 2 (by decide)).seq (hA 9 16 (by decide))))))))
  have hF := (p2_prim (.copy 11 6)).seq (f1.seq (f2.seq ((hA 10 3 (by decide)).seq
    ((hA 10 11 (by decide)).seq ((hA 9 10 (by decide)).seq ((p2_prim (.copy 10 11)).seq
    ((P2.frame ⟨eA 10 2, by decide⟩ p2_appP (by norm_num)).seq ((p2_prim (.copy 2 10)).seq
    ((hA 9 3 (by decide)).seq ((hA 9 4 (by decide)).seq ((hA 9 15 (by decide)).seq
    (e3.seq ((hA 9 6 (by decide)).seq ((hA 9 2 (by decide)).seq (hA 9 16 (by decide))))))))))))))))
  exact ⟨_, _, hP.seq ((P2.ifBlank (i := 0) i1 hR).seq (hW.seq (P2.ifBlank (i := 4) hE hF)))⟩

end Glue

/-! ### The backward scan -/

section Scan

variable (m : ℕ)

/-- **The scan**: compare the first `m` bits of `A` and `B`; if they differ, output both; if they
agree, drop them and go on (at most `f` times); output `[]` when a word runs out. -/
def scanF : ℕ → List Bool → List Bool → List Bool
  | 0, _, _ => []
  | f + 1, A, B => if A = [] then [] else if B = [] then [] else
      if A.take m = B.take m then scanF f (A.drop m) (B.drop m)
      else encodeTuple [A.take m, B.take m]

/-- Output `encodeTuple [x, y]` from tapes `10`, `11`. -/
def outXY : XProg 17 := .seq (appFr 9 10 (by decide)) (appFr 9 11 (by decide))

/-- The scan program on tapes `4` (`A`), `3` (`B`); scratch `10`, `11`, `5`; output `9`. -/
def scanCh : ℕ → XProg 17
  | 0 => skipX
  | f + 1 => .ifBlank 4 skipX (.ifBlank 3 skipX (.seq (.prog (moveT 4 10 m))
      (.seq (.prog (moveT 3 11 m)) (.seq (.prog (.prim (.eq 10 11 5)))
        (.ifBit 5 (.seq (.prog (.prim (.clear 10))) (.seq (.prog (.prim (.clear 11))) (scanCh f)))
          outXY)))))

theorem run_scanCh : ∀ (f : ℕ) (x w g a t c b A B : List Bool),
    Prog.run (XProg.flat (scanCh m f)) (cs2 x w g B A a t [] [] [] c b) 9 = scanF m f A B
  | 0, x, w, g, a, t, c, b, A, B => by
    simp only [scanCh, skipX, XProg.flat]; rw [cs_skip]; rfl
  | f + 1, x, w, g, a, t, c, b, A, B => by
    simp only [scanCh, skipX, XProg.flat, Prog.run_ifBlank, Prog.run_seq, Prog.run_ifBit, scanF]
    by_cases hA : A = []
    · rw [if_pos (show cs2 x w g B A a t [] [] [] c b 4 = [] from hA), if_pos hA, cs_skip]; rfl
    rw [if_neg (show cs2 x w g B A a t [] [] [] c b 4 ≠ [] from hA), if_neg hA]
    by_cases hB : B = []
    · rw [if_pos (show cs2 x w g B A a t [] [] [] c b 3 = [] from hB), if_pos hB, cs_skip]; rfl
    rw [if_neg (show cs2 x w g B A a t [] [] [] c b 3 ≠ [] from hB), if_neg hB, cs_moveT410,
      cs_moveT311, cs_eq]
    by_cases hxy : A.take m = B.take m
    · rw [if_pos (by simp [cs2, hxy]), if_pos hxy, cs_clear10, cs_clear11]
      exact run_scanCh f _ _ _ _ _ _ _ _ _
    · rw [if_neg (by simp [cs2, hxy]), if_neg hxy]
      simp only [outXY, XProg.flat, Prog.run_seq]
      rw [cs_appFr 9 10 _ (by decide) (by decide), upd9, cs_appFr 9 11 _ (by decide) (by decide),
        upd9]
      simp [cs2, Prog.encodeTuple_cons, Prog.encodeTuple_nil]

/-- **The scan is `firstDiff` of the block lists.** -/
theorem scanF_flatten (hm : 0 < m) : ∀ (xs ys : List (List Bool)) (f : ℕ),
    (∀ x ∈ xs, x.length = m) → (∀ y ∈ ys, y.length = m) → xs.length < f →
    scanF m f xs.flatten ys.flatten =
      match firstDiff xs ys with
      | some (x, y) => encodeTuple [x, y]
      | none => []
  | [], ys, f + 1, _, _, _ => by simp [scanF, firstDiff]
  | x :: xs, [], f + 1, hx, _, _ => by
    have h1 : x ≠ [] := by
      intro h; have := hx x (by simp); rw [h] at this; simp at this; omega
    simp [scanF, firstDiff, h1]
  | x :: xs, y :: ys, f + 1, hx, hy, hf => by
    have hxl : x.length = m := hx x (by simp)
    have hyl : y.length = m := hy y (by simp)
    have h1 : x ≠ [] := by intro h; rw [h] at hxl; simp at hxl; omega
    have h2 : y ≠ [] := by intro h; rw [h] at hyl; simp at hyl; omega
    have ex : (x ++ xs.flatten).take m = x := by rw [List.take_append_of_le_length (by omega)]; simp [hxl]
    have ey : (y ++ ys.flatten).take m = y := by rw [List.take_append_of_le_length (by omega)]; simp [hyl]
    have dx : (x ++ xs.flatten).drop m = xs.flatten := by rw [List.drop_append_of_le_length (by omega)]; simp [hxl]
    have dy : (y ++ ys.flatten).drop m = ys.flatten := by rw [List.drop_append_of_le_length (by omega)]; simp [hyl]
    simp only [scanF, List.flatten_cons, firstDiff, ex, ey, dx, dy]
    rw [if_neg (by simp [h1]), if_neg (by simp [h2])]
    by_cases hxy : x = y
    · rw [if_pos hxy, if_pos hxy]
      exact scanF_flatten hm xs ys f (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz]))
        (by simp at hf; omega)
    · rw [if_neg hxy, if_neg hxy]

/-- **The final program**: from the state word, the scan of `r` against `c`. -/
def scProg (f : ℕ) : XProg 17 :=
  .seq (unfrX 0 1 (by decide)) <| .seq (unfrX 0 1 (by decide)) <| .seq (unfrX 0 1 (by decide)) <|
  .seq (unfrX 0 1 (by decide)) <| .seq (unfrX 0 1 (by decide)) <| .seq (unfrX 0 1 (by decide)) <|
  .seq (unfrX 0 3 (by decide)) <| .seq (unfrX 0 4 (by decide)) (scanCh m f)

theorem run_scProg (f : ℕ) (u l p p' a t c r : List Bool) :
    Prog.run (XProg.flat (scProg m f)) (inputStore 0 (stW8 u l p p' a t c r)) 9 = scanF m f r c := by
  simp only [scProg, XProg.flat, Prog.run_seq, stW8, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  rw [inputStore_eq, cs_unfr01, cs_unfr01, cs_unfr01, cs_unfr01, cs_unfr01, cs_unfr01, cs_unfr03,
    cs_unfr04]
  simpa using run_scanCh m f [] (u ++ l ++ p ++ p' ++ a ++ t) [] [] [] [] [] r c

theorem wf_scanCh : ∀ f, (scanCh m f).WF
  | 0 => trivial
  | f + 1 => ⟨trivial, trivial, wf_moveT _ _ _, wf_moveT _ _ _, trivial,
      ⟨trivial, trivial, wf_scanCh f⟩, wf_appFr .., wf_appFr ..⟩

theorem coinFree_scanCh : ∀ f, (scanCh m f).CoinFree
  | 0 => rfl
  | f + 1 => XProg.coinFree_ifBlank _ rfl <| XProg.coinFree_ifBlank _ rfl <|
      XProg.coinFree_seq (coinFree_moveT _ _ _) <| XProg.coinFree_seq (coinFree_moveT _ _ _) <|
      XProg.coinFree_seq rfl <| XProg.coinFree_ifBit _
        (XProg.coinFree_seq rfl (XProg.coinFree_seq rfl (coinFree_scanCh f))) rfl

theorem p2_scanCh : ∀ f, ∃ A B, P2 (scanCh m f) A B
  | 0 => ⟨_, _, p2_prim _⟩
  | f + 1 => by
    obtain ⟨A, B, hA⟩ := p2_appFr
    obtain ⟨A1, B1, h1⟩ := p2_scanCh f
    obtain ⟨_, _, m1⟩ := p2_lf (moveT 4 10 m) (loopFree_moveT _ _ _)
    obtain ⟨_, _, m2⟩ := p2_lf (moveT 3 11 m) (loopFree_moveT _ _ _)
    have hS : P2 skipX 7 2 := p2_prim _
    exact ⟨_, _, P2.ifBlank (i := 4) hS (P2.ifBlank (i := 3) hS (m1.seq (m2.seq
      ((p2_prim (.eq 10 11 5)).seq (P2.ifBit (i := 5) ((p2_prim (.clear 10)).seq
        ((p2_prim (.clear 11)).seq h1)) ((hA 9 10 (by decide)).seq (hA 9 11 (by decide))))))))⟩

theorem wf_scProg (f : ℕ) : (scProg m f).WF :=
  ⟨wf_unfrX .., wf_unfrX .., wf_unfrX .., wf_unfrX .., wf_unfrX .., wf_unfrX .., wf_unfrX ..,
    wf_unfrX .., wf_scanCh m f⟩

theorem coinFree_scProg (f : ℕ) : (scProg m f).CoinFree :=
  XProg.coinFree_seq rfl <| XProg.coinFree_seq rfl <| XProg.coinFree_seq rfl <|
  XProg.coinFree_seq rfl <| XProg.coinFree_seq rfl <| XProg.coinFree_seq rfl <|
  XProg.coinFree_seq rfl <| XProg.coinFree_seq rfl (coinFree_scanCh m f)

theorem p2_scProg (f : ℕ) : ∃ A B, P2 (scProg m f) A B := by
  obtain ⟨A, B, h⟩ := p2_scanCh m f
  have hU := p2_unfrX
  exact ⟨_, _, (hU 0 1 (by decide)).seq ((hU 0 1 (by decide)).seq ((hU 0 1 (by decide)).seq
    ((hU 0 1 (by decide)).seq ((hU 0 1 (by decide)).seq ((hU 0 1 (by decide)).seq
    ((hU 0 3 (by decide)).seq ((hU 0 4 (by decide)).seq h)))))))⟩

end Scan

end Foundations.MerkleDamgard.MDQ
