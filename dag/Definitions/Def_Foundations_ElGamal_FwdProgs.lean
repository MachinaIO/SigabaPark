import Definitions.Def_Foundations_MachineRoutine
import Definitions.Def_Foundations_ElGamal_PreKits
import SigabaNeoStd.Machines.Pack.Restrict
import SigabaNeoStd.Machines.Prog.Lookup

/-!
# The tape programs of the ElGamal forwarding handler kit

Loop-free, coin-free tape programs on `31` registers used by the forwarding routines of
`Def_Foundations_ElGamal_FwdKit` (the cipher adversary of Theorem 11.5, Boneh–Shoup v0.6,
Section 11.5.2), with their exact semantics:

* register files (`stOf`, `RegB`, `srunsReg`, `denote_reg`): a program on registers framed into
  the routine's store is a phase on stores (`SRuns`) within `pcount p (2 (B + pcount p) + 5)` steps,
  **independently of the length of the query tape**, which is not a register;
* `post1` (channel `1`): `run_post1_blank` (answer `view g^α`, state `encodeTuple [view g^α, g^β]`
  from the two outputs of the PreKDF machine) and `run_post1_some` (answer the first component of
  the state);
* `front0` (channel `0`): `run_parse0`, `run_parse0_pair`, `run_rest0` (two frames parsed from
  the cut query, re-encoded and compared, equal lengths, lengths in the message space by a table
  of the message lengths, two-component state; the host's query word `frame C ++ 1^lim`);
* `ans0` (channel `0`): `run_ans0` (answer `encodeTuple [v, c]`, state `encodeTuple [a]`);
* the embeddings of the routines' tapes (`regE`, `eB`, `eT`, `eQ`, `layout_eq`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.ElGamalFK

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine

/-! ### Register files: stores seen through an embedding -/

section Reg

variable {R n : ℕ} (regE : Fin R ↪ Fin n)

/-- The store with the word `q` on tape `0` (not a register), the registers `regs`, and every
other tape blank. -/
def stOf (q : List Bool) (regs : Fin R → List Bool) : Fin n → List Bool :=
  embedF regE (fun t => if t.val = 0 then q else []) regs

theorem stOf_reg (q : List Bool) (regs : Fin R → List Bool) (r : Fin R) :
    stOf regE q regs (regE r) = regs r := embedF_apply_self _ _ _ _

theorem stOf_comp (q : List Bool) (regs : Fin R → List Bool) :
    (fun r => stOf regE q regs (regE r)) = regs := funext fun r => stOf_reg regE q regs r

theorem stOf_embed (q : List Bool) (regs b : Fin R → List Bool) :
    embedF regE (stOf regE q regs) b = stOf regE q b := embedF_embedF _ _ _ _

theorem stOf_out (q : List Bool) (regs : Fin R → List Bool) (t : Fin n)
    (ht : t ∉ Set.range regE) : stOf regE q regs t = if t.val = 0 then q else [] := by
  unfold stOf embedF
  rw [MultiTapeTM.partialInv_eq_none regE ht]
  rfl

theorem stOf_update (q : List Bool) (regs : Fin R → List Bool) (r : Fin R) (w : List Bool) :
    Function.update (stOf regE q regs) (regE r) w = stOf regE q (Function.update regs r w) := by
  funext t
  by_cases ht : t ∈ Set.range regE
  · obtain ⟨j, rfl⟩ := ht
    rw [stOf_reg]
    by_cases hj : j = r
    · subst hj; simp
    · rw [Function.update_of_ne (fun h => hj (regE.injective h)), stOf_reg,
        Function.update_of_ne hj]
  · rw [Function.update_of_ne (by rintro rfl; exact ht ⟨r, rfl⟩), stOf_out _ _ _ _ ht,
      stOf_out _ _ _ _ ht]

/-- The stores of the register file with registers at most `B` long. -/
def RegB (B : ℕ) (s : Fin n → List Bool) : Prop :=
  ∃ q regs, s = stOf regE q regs ∧ ∀ r, (regs r).length ≤ B

variable {Op : Type} [DecidableEq Op]

/-- **A loop-free coin-free program on the registers is a phase on stores** (lifted to the host's
channels), within `pcount p (2 (B + pcount p) + 5)` steps from registers of at most `B` bits. -/
theorem srunsReg {ops' : ℕ} (p : Prog R) (hlf : p.LoopFree) (B : ℕ) :
    SRuns (liftOps (ops' := ops') (XProg.compile (XProg.frame regE (XProg.prog p))))
      (pcount p * (2 * (B + pcount p) + 5)) (RegB regE B)
      fun s => ProbOracleComp.sample (XProg.denote (XProg.frame regE (XProg.prog p)) s) := by
  refine SRuns.lift fun s hs => ?_
  have hwf : (XProg.frame regE (XProg.prog p)).WF := ElGamalM.wf_of_lf p hlf
  refine (XProg.compile_runsWordsT _ hwf [] (fun t => (s t).length) s [] (fun _ => le_rfl)).mono ?_
  obtain ⟨q, regs, rfl, hB⟩ := hs
  show Prog.timeBoundT p (fun j => (stOf regE q regs (regE j)).length) ≤ _
  exact timeBoundT_le_pcount p hlf _ (fun j => by rw [stOf_reg]; exact hB j)

/-- The law of a register program on a register store. -/
theorem denote_reg (p : Prog R) (hcf : p.CoinFree) (q : List Bool) (regs : Fin R → List Bool) :
    XProg.denote (XProg.frame regE (XProg.prog p)) (stOf regE q regs) =
      pure (stOf regE q (Prog.run p regs)) := by
  show embedF regE _ <$> Prog.denote p _ = _
  rw [stOf_comp, Prog.denote_eq_run_of_coinFree p hcf, map_pure, stOf_embed]

theorem length_run_le (p : Prog R) (hlf : p.LoopFree) (hcf : p.CoinFree) (B : ℕ)
    (regs : Fin R → List Bool) (hB : ∀ r, (regs r).length ≤ B) (r : Fin R) :
    (Prog.run p regs r).length ≤ B + pcount p := by
  have h := lenBoundT_spec p (fun _ => B) regs hB (Prog.run p regs) (by
    rw [Prog.law, Prog.denote_eq_run_of_coinFree p hcf]; simp)
  exact (h r).trans (lenBoundT_le_pcount p hlf _ (fun _ => le_rfl) r)

end Reg

/-! ### Clearing registers -/

section Clr

variable {R : ℕ}

/-- Clear the listed registers. -/
def clrP (i : Fin R) : List (Fin R) → Prog R
  | [] => .prim (.clear i)
  | j :: js => .seq (.prim (.clear i)) (clrP j js)

theorem run_clrP (i : Fin R) : ∀ (js : List (Fin R)) (s : Store R),
    Prog.run (clrP i js) s = fun t => if t = i ∨ t ∈ js then [] else s t
  | [], s => by
    funext t
    simp only [clrP, Prog.run_prim, Prim.apply, Function.update_apply, List.not_mem_nil, or_false]
  | j :: js, s => by
    funext t
    simp only [clrP, Prog.run_seq, Prog.run_prim, Prim.apply, run_clrP j js,
      Function.update_apply, List.mem_cons]
    by_cases h1 : t = i <;> by_cases h2 : t = j <;> by_cases h3 : t ∈ js <;> simp [h1, h2, h3]

theorem lf_clrP (i : Fin R) : ∀ js, (clrP i js).LoopFree
  | [] => trivial
  | j :: js => ⟨trivial, lf_clrP j js⟩

theorem cf_clrP (i : Fin R) : ∀ js, (clrP i js).CoinFree
  | [] => rfl
  | j :: js => by
    have := cf_clrP j js
    simp only [Prog.CoinFree, clrP, Prog.coinFreeB, Bool.and_eq_true] at *
    exact ⟨trivial, this⟩

theorem pcount_clrP (i : Fin R) : ∀ js, pcount (clrP i js) = js.length + 1
  | [] => rfl
  | j :: js => by simp only [clrP, pcount, pcount_clrP j js, List.length_cons]; omega

end Clr

/-! ### Channel `1`: the post-processing program on `31` registers

Registers: `0` answer, `1` state, `7` flag, `9`, `10` scratch, `20` copy of the state, `21` the
word `a`, `27` the first output, `28` the word `g^β`, `29` the machines' input, `30` the second
output. -/

section Post1

open ElGamalM

variable (nB : ℕ)

/-- The state is blank: answer `a` (the first frame of the first output) and write the state
`frame a ++ frame g^β`, `g^β` the second frame of the first frame of the second output. -/
def then1 : Prog 31 :=
  .seq (rdN 21 27 7 nB) <| .seq (rdN 9 30 7 nB) <| .seq (rdN 10 9 7 nB) <|
  .seq (rdN 28 9 7 nB) <| .seq (.prim (.copy 0 21)) <| .seq (frmN 1 21 nB) (frmN 1 28 nB)

/-- The state is not blank: answer its first frame. -/
def else1 : Prog 31 := .seq (.prim (.copy 20 1)) (rdN 0 20 7 nB)

/-- **The post-processing of channel `1`.** -/
def post1 : Prog 31 :=
  .seq (.ifBlank 1 (then1 nB) (else1 nB)) (clrP 27 [30, 29, 21, 9, 10, 28, 20, 7])

theorem lf_post1 : (post1 nB).LoopFree :=
  ⟨⟨⟨lf_rdN _ _ _ _, lf_rdN _ _ _ _, lf_rdN _ _ _ _, lf_rdN _ _ _ _, trivial, lf_frmN _ _ _,
    lf_frmN _ _ _⟩, ⟨trivial, lf_rdN _ _ _ _⟩⟩, lf_clrP _ _⟩

theorem cf_post1 : (post1 nB).CoinFree := by
  have h1 := cf_rdN (21 : Fin 31) 27 7 nB
  have h2 := cf_rdN (9 : Fin 31) 30 7 nB
  have h3 := cf_rdN (10 : Fin 31) 9 7 nB
  have h4 := cf_rdN (28 : Fin 31) 9 7 nB
  have h5 := cf_frmN (1 : Fin 31) 21 nB
  have h6 := cf_frmN (1 : Fin 31) 28 nB
  have h7 := cf_rdN (0 : Fin 31) 20 7 nB
  have h8 := cf_clrP (27 : Fin 31) [30, 29, 21, 9, 10, 28, 20, 7]
  simp only [Prog.CoinFree, post1, then1, else1, Prog.coinFreeB, Bool.and_eq_true] at *
  exact ⟨⟨⟨h1, h2, h3, h4, trivial, h5, h6⟩, trivial, h7⟩, h8⟩

theorem pcount_post1 : pcount (post1 nB) = 50 * nB + 26 := by
  simp only [post1, then1, else1, pcount, pcount_rdN, pcount_frmN, pcount_clrP,
    List.length_cons, List.length_nil]
  omega

/-- The registers before the post-processing, on a blank state. -/
def in1 (o₁ w o₂ : List Bool) : Store 31 := fun r =>
  if r = 27 then o₁ else if r = 29 then w else if r = 30 then o₂ else []

/-- **Channel `1` on a blank state.** -/
theorem run_post1_blank (va pw eb r₁ r₂ w : List Bool) (hva : va.length < nB)
    (hvb : (MultiTapeTM.frame pw ++ MultiTapeTM.frame eb).length < nB) :
    Prog.run (post1 nB) (in1 (MultiTapeTM.frame va ++ r₁) w
      (MultiTapeTM.frame (MultiTapeTM.frame pw ++ MultiTapeTM.frame eb) ++ r₂)) =
      fun r => if r = 0 then va else if r = 1 then MultiTapeTM.frame va ++ MultiTapeTM.frame eb
        else [] := by
  have hl : (MultiTapeTM.frame pw ++ MultiTapeTM.frame eb).length =
      2 * pw.length + 2 * eb.length + 2 := by simp [Prog.length_frame]; omega
  simp only [post1, Prog.run_seq, Prog.run_ifBlank]
  rw [if_pos (by simp [in1])]
  simp only [then1, Prog.run_seq, Prog.run_prim]
  rw [run_rdN (o := (21 : Fin 31)) (x := 27) (d := 7) (by decide) (by decide) (by decide) va r₁ nB _ (by simp [in1]) (by simp [in1]) hva]
  rw [run_rdN (o := (9 : Fin 31)) (x := 30) (d := 7) (by decide) (by decide) (by decide) (MultiTapeTM.frame pw ++ MultiTapeTM.frame eb)
    r₂ nB _ (by simp [in1, Function.update_apply]) (by simp [in1, Function.update_apply]) hvb]
  rw [run_rdN (o := (10 : Fin 31)) (x := 9) (d := 7) (by decide) (by decide) (by decide) pw (MultiTapeTM.frame eb) nB _
    (by simp [in1, Function.update_apply]) (by simp [in1, Function.update_apply]) (by omega)]
  rw [run_rdN (o := (28 : Fin 31)) (x := 9) (d := 7) (by decide) (by decide) (by decide) eb [] nB _
    (by simp [in1, Function.update_apply]) (by simp [in1, Function.update_apply]) (by omega)]
  rw [run_frmN (o := (1 : Fin 31)) (a := 21) (by decide) nB _ (by simp [Prim.apply, in1, Function.update_apply]; omega)]
  rw [run_frmN (o := (1 : Fin 31)) (a := 28) (by decide) nB _ (by simp [Prim.apply, in1, Function.update_apply]; omega)]
  rw [run_clrP]
  funext r
  fin_cases r <;> simp [Prim.apply, in1, Function.update_apply]

/-- The registers before the post-processing, on a non-blank state. -/
def in1' (st o₁ w o₂ : List Bool) : Store 31 := fun r =>
  if r = 1 then st else if r = 27 then o₁ else if r = 29 then w else if r = 30 then o₂ else []

/-- **Channel `1` on a non-blank state** `frame a ++ rest`: answer `a`. -/
theorem run_post1_some (a rest o₁ w o₂ : List Bool) (ha : a.length < nB) :
    Prog.run (post1 nB) (in1' (MultiTapeTM.frame a ++ rest) o₁ w o₂) =
      fun r => if r = 0 then a else if r = 1 then MultiTapeTM.frame a ++ rest else [] := by
  simp only [post1, Prog.run_seq, Prog.run_ifBlank]
  rw [if_neg (by simp [in1', Prog.length_frame, ← List.length_eq_zero_iff])]
  simp only [else1, Prog.run_seq, Prog.run_prim]
  rw [run_rdN (o := (0 : Fin 31)) (x := 20) (d := 7) (by decide) (by decide) (by decide) a rest nB _
    (by simp [Prim.apply, in1', Function.update_apply]) (by simp [Prim.apply, in1', Function.update_apply]) ha]
  rw [run_clrP]
  funext r
  fin_cases r <;> simp [Prim.apply, in1', Function.update_apply]

end Post1

/-! ### Channel `0`: the front program on `31` registers

Registers: `1` state, `2` the cut query `C`, `4` parse copy, `5`, `6` the parsed words, `7` flag,
`8` re-encoding, `9` scratch, `12` re-encoding test, `13`, `14` zeroed words, `15` length test,
`16`, `17` message tests, `18`, `19` lookup scratch, `20` state copy, `21` scratch, `22` the
two-component test, `23` validity, `24` the query word for the host. -/

section Front0

open ElGamalM

variable {R : ℕ}

/-- Append `j` bits `true`. -/
def snocs (i : Fin R) : ℕ → Prog R
  | 0 => Prog.nop i
  | j + 1 => .seq (.prim (.snoc i true)) (snocs i j)

theorem run_snocs (i : Fin R) : ∀ (j : ℕ) (s : Store R),
    Prog.run (snocs i j) s = Function.update s i (s i ++ List.replicate j true)
  | 0, s => by simp [snocs]
  | j + 1, s => by
    rw [snocs, Prog.run_seq, Prog.run_prim, run_snocs i j]
    funext t
    by_cases ht : t = i
    · subst ht; simp [Prim.apply]; rw [← List.replicate_succ, List.replicate_succ']
    · simp [Prim.apply, ht]

theorem lf_snocs (i : Fin R) : ∀ j, (snocs i j).LoopFree
  | 0 => trivial
  | j + 1 => ⟨trivial, lf_snocs i j⟩

theorem cf_snocs (i : Fin R) : ∀ j, (snocs i j).CoinFree
  | 0 => rfl
  | j + 1 => by
    have := cf_snocs i j
    simp only [Prog.CoinFree, snocs, Prog.coinFreeB, Bool.and_eq_true] at *
    exact ⟨trivial, this⟩

theorem pcount_snocs (i : Fin R) : ∀ j, pcount (snocs i j) = j + 1
  | 0 => rfl
  | j + 1 => by simp only [snocs, pcount, pcount_snocs i j]; omega

/-- The zeroing digit operation. -/
def zeroOp : DigitOp := fun _ _ c => (false, c)

theorem carryOp_zeroOp (a b : List Bool) :
    (carryOp zeroOp a b).2 = List.replicate a.length false := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih => simp [carryOp, zeroOp, ih, List.replicate_succ]

/-- The shape of a frame reading on an arbitrary word. -/
theorem rdN_shape {o x d : Fin R} (hox : o ≠ x) (hod : o ≠ d) (hxd : x ≠ d) (n : ℕ)
    (s : Store R) (hd : s d = []) :
    ∃ e X : List Bool, e.length ≤ n ∧
      Prog.run (rdN o x d n) s = Function.update (Function.update s o (s o ++ e)) x X := by
  obtain ⟨e, he, hl⟩ := rdLoop_append (x := x) (d := d) hox hod n s
  refine ⟨e, Prog.run (rdN o x d n) s x, hl, funext fun t => ?_⟩
  by_cases hto : t = o
  · subst hto
    rw [Function.update_of_ne hox, Function.update_self, rdN, Prog.run_seq, Prog.run_prim,
      Prim.apply, Function.update_of_ne hod, he]
  · by_cases htx : t = x
    · subst htx; simp
    · rw [Function.update_of_ne htx, Function.update_of_ne hto]
      by_cases htd : t = d
      · subst htd
        rw [hd, rdN, Prog.run_seq, Prog.run_prim, Prim.apply, Function.update_self]
      · exact run_of_preserves _ (lf_rdN _ _ _ _) (rdN_preserves hto htx htd n) s

variable (n lim : ℕ) (lens : List ℕ)

/-- The table of the message lengths (zeroed words), each with value `[true]`. -/
def lenTbl : List (List Bool × List Bool) := lens.map fun l => (List.replicate l false, [true])

/-- Parse two frames from the cut query. -/
def parse0 : Prog 31 := .seq (.prim (.copy 4 2)) <| .seq (rdN 5 4 7 n) (rdN 6 4 7 n)

/-- Conjunction of one-bit words. -/
def andOp : DigitOp := fun x y _ => (x && y, false)

theorem carryOp_andOp (x y : Bool) : (carryOp andOp [x] [y]).2 = [x && y] := by
  simp [carryOp, andOp]

/-- The two-component test of the state: `22 := [rest ≠ []]` after the first frame. -/
def twoP : Prog 31 :=
  .seq (.prim (.snoc 22 false)) <| .ifBlank 1 (Prog.nop 0) (.seq (.prim (.copy 20 1)) <|
    .seq (rdN 21 20 7 n) <| .ifBlank 20 (Prog.nop 0) (.seq (.prim (.clear 22)) (.prim (.snoc 22 true))))

/-- The tests and the query word. -/
def rest0 : Prog 31 :=
  .seq (.prim (.copy 9 5)) <| .seq (frmN 8 9 n) <| .seq (.prim (.copy 9 6)) <|
  .seq (frmN 8 9 n) <| .seq (.prim (.eq 8 2 12)) <|
  .seq (.prim (.copy 13 5)) <| .seq (.prim (.carry zeroOp 13 13)) <|
  .seq (.prim (.copy 14 6)) <| .seq (.prim (.carry zeroOp 14 14)) <|
  .seq (.prim (.eq 13 14 15)) <|
  .seq (lookupP 13 18 19 16 (lenTbl lens) [false]) <|
  .seq (lookupP 14 18 19 17 (lenTbl lens) [false]) <| .seq (twoP n) <|
  .seq (.prim (.copy 23 12)) <| .seq (.prim (.carry andOp 23 15)) <|
  .seq (.prim (.carry andOp 23 16)) <| .seq (.prim (.carry andOp 23 17)) <|
  .seq (.prim (.carry andOp 23 22)) <|
  .seq (.ifBit 23 (.seq (.prim (.copy 9 2)) <| .seq (frmN 24 9 n) (snocs 24 lim))
    (.prim (.clear 23))) <|
  clrP 2 [4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]

/-- **The front program of channel `0`.** -/
def front0 : Prog 31 := .seq (parse0 n) (rest0 n lim lens)

/-- Whether a state word has two components (for the encoded states). -/
def two : ElGamalR.FSt → Bool
  | some (_, some _) => true
  | _ => false

/-- The registers before the front program. -/
def in0 (st C : List Bool) : Store 31 := fun r => if r = 1 then st else if r = 2 then C else []

/-- The registers after the front program. -/
def out0 (st C : List Bool) (b : Bool) : Store 31 := fun r =>
  if r = 1 then st else if r = 23 then (if b then [true] else [])
  else if r = 24 then (if b then MultiTapeTM.frame C ++ List.replicate lim true else []) else []

end Front0

section Front0Run

open ElGamalM

variable (n lim : ℕ) (lens : List ℕ)

theorem lookupV_lenTbl (x : ℕ) :
    lookupV (lenTbl lens) [false] (List.replicate x false) = [decide (x ∈ lens)] := by
  unfold lenTbl
  rw [lookupV_const]
  by_cases h : x ∈ lens
  · rw [if_pos ⟨x, h, rfl⟩]; simp [h]
  · rw [if_neg ?_]
    · simp [h]
    rintro ⟨l, hl, he⟩
    have := congrArg List.length he
    simp at this
    exact h (this ▸ hl)

/-- The store after parsing. -/
def mid0 (st C X M₀ M₁ : List Bool) : Store 31 := fun r =>
  if r = 1 then st else if r = 2 then C else if r = 4 then X else if r = 5 then M₀
  else if r = 6 then M₁ else []

theorem run_parse0 (st C : List Bool) : ∃ X M₀ M₁, M₀.length ≤ n ∧ M₁.length ≤ n ∧
    Prog.run (parse0 n) (in0 st C) = mid0 st C X M₀ M₁ := by
  simp only [parse0, Prog.run_seq, Prog.run_prim]
  obtain ⟨e₀, X₀, h₀, he₀⟩ := rdN_shape (o := (5 : Fin 31)) (x := 4) (d := 7) (by decide)
    (by decide) (by decide) n (Prim.apply (.copy 4 2) (in0 st C)) (by simp [Prim.apply, in0])
  rw [he₀]
  obtain ⟨e₁, X₁, h₁, he₁⟩ := rdN_shape (o := (6 : Fin 31)) (x := 4) (d := 7) (by decide)
    (by decide) (by decide) n (Function.update (Function.update (Prim.apply (.copy 4 2) (in0 st C))
      5 (Prim.apply (.copy 4 2) (in0 st C) 5 ++ e₀)) 4 X₀)
    (by simp [Prim.apply, in0, Function.update_apply])
  rw [he₁]
  refine ⟨X₁, e₀, e₁, h₀, h₁, ?_⟩
  funext r
  fin_cases r <;> simp [Prim.apply, in0, mid0, Function.update_apply]

theorem run_parse0_pair (st a a' : List Bool) (ha : a.length < n) (ha' : a'.length < n) :
    Prog.run (parse0 n) (in0 st (MultiTapeTM.frame a ++ MultiTapeTM.frame a')) =
      mid0 st (MultiTapeTM.frame a ++ MultiTapeTM.frame a') [] a a' := by
  simp only [parse0, Prog.run_seq, Prog.run_prim]
  rw [run_rdN (o := (5 : Fin 31)) (x := 4) (d := 7) (by decide) (by decide) (by decide) a
    (MultiTapeTM.frame a') n _ (by simp [Prim.apply, in0]) (by simp [Prim.apply, in0]) ha]
  rw [run_rdN (o := (6 : Fin 31)) (x := 4) (d := 7) (by decide) (by decide) (by decide) a'
    [] n _ (by simp [Prim.apply, in0, Function.update_apply])
    (by simp [Prim.apply, in0, Function.update_apply]) ha']
  funext r
  fin_cases r <;> simp [Prim.apply, in0, mid0, Function.update_apply]

/-- The test of the front program. -/
def cond0 (C M₀ M₁ : List Bool) (tw : Bool) : Bool :=
  decide (MultiTapeTM.frame M₀ ++ MultiTapeTM.frame M₁ = C) &&
    decide (List.replicate M₀.length false = List.replicate M₁.length false) &&
    decide (M₀.length ∈ lens) && decide (M₁.length ∈ lens) && tw

set_option maxHeartbeats 4000000 in
theorem run_rest0 (st C X M₀ M₁ : List Bool) (tw : Bool) (hM₀ : M₀.length ≤ n)
    (hM₁ : M₁.length ≤ n) (hC : C.length ≤ n)
    (hst : (st = [] ∧ tw = false) ∨
      ∃ a rest, st = MultiTapeTM.frame a ++ rest ∧ a.length < n ∧ tw = decide (rest ≠ [])) :
    Prog.run (rest0 n lim lens) (mid0 st C X M₀ M₁) = out0 lim st C (cond0 lens C M₀ M₁ tw) := by
  simp only [rest0, Prog.run_seq, Prog.run_prim]
  rw [run_frmN (o := (8 : Fin 31)) (a := 9) (by decide) n
    (Prim.apply (.copy 9 5) (mid0 st C X M₀ M₁)) (by simp [Prim.apply, mid0]; omega)]
  rw [run_frmN (o := (8 : Fin 31)) (a := 9) (by decide) n _
    (by simp [Prim.apply, mid0, Function.update_apply]; omega)]
  rw [run_lookupP (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [run_lookupP (by decide) (by decide) (by decide) (by decide) (by decide)]
  simp only [twoP, Prog.run_seq, Prog.run_prim, Prog.run_ifBlank]
  rcases hst with ⟨rfl, rfl⟩ | ⟨a, rest, rfl, ha, rfl⟩
  · rw [if_pos (by simp [Prim.apply, mid0, Function.update_apply])]
    simp only [Prog.run_nop]
    rw [Prog.run_ifBit, if_neg (by simp [Prim.apply, mid0, Function.update_apply, carryOp_andOp,
      carryOp_zeroOp, lookupV_lenTbl])]
    rw [run_clrP]
    funext r
    fin_cases r <;> simp [Prim.apply, mid0, out0, cond0, Function.update_apply]
  · rw [if_neg (by simp [Prim.apply, mid0, Function.update_apply, Prog.length_frame,
      ← List.length_eq_zero_iff])]
    rw [run_rdN (o := (21 : Fin 31)) (x := 20) (d := 7) (by decide) (by decide) (by decide) a rest
      n _ (by simp [Prim.apply, mid0, Function.update_apply])
      (by simp [Prim.apply, mid0, Function.update_apply]) ha]
    by_cases hr : rest = []
    · rw [if_pos (by simp [Prim.apply, mid0, Function.update_apply, hr])]
      simp only [Prog.run_nop]
      rw [Prog.run_ifBit, if_neg (by simp [Prim.apply, mid0, Function.update_apply, carryOp_andOp,
        carryOp_zeroOp, lookupV_lenTbl])]
      rw [run_clrP]
      funext r
      fin_cases r <;> simp [Prim.apply, mid0, out0, cond0, Function.update_apply, hr]
    · rw [if_neg (by simp [Prim.apply, mid0, Function.update_apply, hr])]
      by_cases hc : cond0 lens C M₀ M₁ true = true
      · rw [Prog.run_ifBit, if_pos (by
          simp only [cond0, Bool.and_true] at hc
          simpa [Prim.apply, mid0, Function.update_apply, carryOp_andOp, carryOp_zeroOp,
            lookupV_lenTbl] using hc)]
        simp only [Prog.run_seq, Prog.run_prim]
        rw [run_frmN (o := (24 : Fin 31)) (a := 9) (by decide) n _
          (by simp [Prim.apply, mid0, Function.update_apply]; omega)]
        rw [run_snocs, run_clrP]
        have hc' : decide (rest ≠ []) = true := by simp [hr]
        rw [hc']
        have hc2 := hc
        simp only [cond0, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hc2
        funext r
        fin_cases r <;> simp [Prim.apply, mid0, out0, Function.update_apply, hc, carryOp_andOp,
          carryOp_zeroOp, lookupV_lenTbl, hc2]
      · rw [Prog.run_ifBit, if_neg (by
          simp only [cond0, Bool.and_true] at hc
          simpa [Prim.apply, mid0, Function.update_apply, carryOp_andOp, carryOp_zeroOp,
            lookupV_lenTbl] using hc)]
        rw [run_clrP]
        have hc' : decide (rest ≠ []) = true := by simp [hr]
        rw [hc']
        funext r
        fin_cases r <;> simp [Prim.apply, mid0, out0, Function.update_apply, hc]

end Front0Run

/-! ### Channel `0`: the answer program -/

section Ans0

open ElGamalM

variable (n : ℕ)

/-- After the host's answer `c` (register `25`): answer `encodeTuple [v, c]`, state
`encodeTuple [a]`, for the state `encodeTuple [a, v]`. -/
def ans0 : Prog 31 :=
  .seq (.prim (.copy 20 1)) <| .seq (rdN 21 20 7 n) <| .seq (rdN 26 20 7 n) <|
  .seq (frmN 0 26 n) <| .seq (.prim (.copy 9 25)) <| .seq (frmN 0 9 n) <|
  .seq (.prim (.clear 1)) <| .seq (frmN 1 21 n) <| clrP 20 [21, 26, 9, 23, 24, 25, 7]

theorem lf_ans0 : (ans0 n).LoopFree :=
  ⟨trivial, lf_rdN _ _ _ _, lf_rdN _ _ _ _, lf_frmN _ _ _, trivial, lf_frmN _ _ _, trivial,
    lf_frmN _ _ _, lf_clrP _ _⟩

theorem cf_ans0 : (ans0 n).CoinFree := by
  have h1 := cf_rdN (21 : Fin 31) 20 7 n
  have h2 := cf_rdN (26 : Fin 31) 20 7 n
  have h3 := cf_frmN (0 : Fin 31) 26 n
  have h4 := cf_frmN (0 : Fin 31) 9 n
  have h5 := cf_frmN (1 : Fin 31) 21 n
  have h6 := cf_clrP (20 : Fin 31) [21, 26, 9, 23, 24, 25, 7]
  simp only [Prog.CoinFree, ans0, Prog.coinFreeB, Bool.and_eq_true] at *
  exact ⟨trivial, h1, h2, h3, trivial, h4, trivial, h5, h6⟩

theorem pcount_ans0 : pcount (ans0 n) = 31 * n + 21 := by
  simp only [ans0, pcount, pcount_rdN, pcount_frmN, pcount_clrP, List.length_cons,
    List.length_nil]
  omega

/-- The registers after the host's answer. -/
def inA (a v Q c : List Bool) : Store 31 := fun r =>
  if r = 1 then MultiTapeTM.frame a ++ MultiTapeTM.frame v else if r = 23 then [true]
  else if r = 24 then Q else if r = 25 then c else []

theorem run_ans0 (a v Q c : List Bool) (ha : a.length < n) (hv : v.length < n)
    (hc : c.length ≤ n) :
    Prog.run (ans0 n) (inA a v Q c) = fun r =>
      if r = 0 then MultiTapeTM.frame v ++ MultiTapeTM.frame c
      else if r = 1 then MultiTapeTM.frame a else [] := by
  simp only [ans0, Prog.run_seq, Prog.run_prim]
  rw [run_rdN (o := (21 : Fin 31)) (x := 20) (d := 7) (by decide) (by decide) (by decide) a
    (MultiTapeTM.frame v) n _ (by simp [Prim.apply, inA]) (by simp [Prim.apply, inA]) ha]
  rw [run_rdN (o := (26 : Fin 31)) (x := 20) (d := 7) (by decide) (by decide) (by decide) v
    [] n _ (by simp [Prim.apply, inA, Function.update_apply])
    (by simp [Prim.apply, inA, Function.update_apply]) hv]
  rw [run_frmN (o := (0 : Fin 31)) (a := 26) (by decide) n _
    (by simp [Prim.apply, inA, Function.update_apply]; omega)]
  rw [run_frmN (o := (0 : Fin 31)) (a := 9) (by decide) n _
    (by simp [Prim.apply, inA, Function.update_apply]; omega)]
  rw [run_frmN (o := (1 : Fin 31)) (a := 21) (by decide) n _
    (by simp [Prim.apply, inA, Function.update_apply]; omega)]
  rw [run_clrP]
  funext r
  fin_cases r <;> simp [Prim.apply, inA, Function.update_apply]

end Ans0

/-! ### The tapes of the routines -/

section Tapes

variable (M : Machine)

/-- The number of scratch tapes: `27` registers and the machine block. -/
abbrev mS : ℕ := 27 + mTapes M

theorem val_inW : (inW M).val = M.tapes + M.tapes + 1 := by simp [inW]
theorem val_outW : (outW M).val = M.tapes + M.tapes := by simp [outW]

/-- The machine block: tape `30 + j`. -/
def eB : Fin (mTapes M) ↪ Fin (mS M + 3) :=
  ⟨fun j => ⟨30 + j.val, by have := j.isLt; simp only [mS]; omega⟩, fun a b h => by
    simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩

/-- The tape of a register. -/
def rv (r : Fin 31) : ℕ :=
  if r.val < 29 then r.val + 1 else if r.val = 29 then 30 + (M.tapes + M.tapes + 1)
  else 30 + (M.tapes + M.tapes)

/-- The registers: `r ↦ r + 1` for `r < 29`, the machine block's input and output for `29`,
`30`. -/
def regE : Fin 31 ↪ Fin (mS M + 3) :=
  ⟨fun r => ⟨rv M r, by unfold rv; simp only [mS, mTapes]; split_ifs <;> omega⟩, fun a b h => by
    simp only [Fin.mk.injEq, rv] at h
    have := a.isLt; have := b.isLt
    apply Fin.ext
    split_ifs at h <;> omega⟩

theorem regE_29 : regE M 29 = eB M (inW M) := by
  apply Fin.ext; show rv M 29 = 30 + (inW M).val; simp [rv, val_inW]
theorem regE_30 : regE M 30 = eB M (outW M) := by
  apply Fin.ext; show rv M 30 = 30 + (outW M).val; simp [rv, val_outW]

theorem val_regE_lt (r : Fin 31) (h : r.val < 29) : (regE M r).val = r.val + 1 := by
  simp [regE, rv, h]

theorem val_regE_ge (r : Fin 31) (h : 29 ≤ r.val) : 30 ≤ (regE M r).val := by
  simp only [regE, rv, Function.Embedding.coeFn_mk]
  split_ifs <;> omega

/-- The block tapes other than its input and output are not registers. -/
theorem eB_not_reg (j : Fin (mTapes M)) (hj : j ≠ inW M) (ho : j ≠ outW M) :
    eB M j ∉ Set.range (regE M) := by
  rintro ⟨r, hr⟩
  have hv := congrArg Fin.val hr
  change rv M r = 30 + j.val at hv
  have hi := val_inW M
  have hoo := val_outW M
  have hj' : j.val ≠ (inW M).val := fun h' => hj (Fin.ext h')
  have ho' : j.val ≠ (outW M).val := fun h' => ho (Fin.ext h')
  unfold rv at hv
  split_ifs at hv <;> omega

/-- The tape of the query (`0`) is not a register. -/
theorem zero_not_reg : (⟨0, by simp⟩ : Fin (mS M + 3)) ∉ Set.range (regE M) := by
  rintro ⟨r, hr⟩
  by_cases h : r.val < 29
  · have := val_regE_lt M r h; rw [hr] at this; simp at this
  · have := val_regE_ge M r (by omega); rw [hr] at this; simp at this

/-- The prefix phase: output register `2`, input the query tape, mark register `3`. -/
def eT : Fin 3 ↪ Fin (mS M + 3) :=
  ⟨![regE M 2, ⟨0, by simp⟩, regE M 3], by
    intro a b h
    have h2 := val_regE_lt M 2 (by decide)
    have h3 := val_regE_lt M 3 (by decide)
    fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]⟩

/-- The query phase: output register `25`, input register `24`, mark register `3`. -/
def eQ : Fin 3 ↪ Fin (mS M + 3) :=
  ⟨![regE M 25, regE M 24, regE M 3], by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [(regE M).injective.eq_iff]⟩

/-- The layout of the inlining kit in registers. -/
def regs0 (a st : List Bool) : Store 31 := fun r => if r = 0 then a else if r = 1 then st else []

theorem layout_eq (q a st : List Bool) :
    Inline.layout q a st = stOf (regE M) q (regs0 a st) := by
  funext t
  by_cases ht : t ∈ Set.range (regE M)
  · obtain ⟨r, rfl⟩ := ht
    rw [stOf_reg]
    by_cases h : r.val < 29
    · have hv := val_regE_lt M r h
      simp only [Inline.layout, hv, regs0]
      by_cases h0 : r = 0
      · subst h0; simp
      · by_cases h1 : r = 1
        · subst h1; simp
        · have : r.val ≠ 0 := fun h' => h0 (Fin.ext h')
          have : r.val ≠ 1 := fun h' => h1 (Fin.ext h')
          simp [h0, h1]; omega
    · have hv := val_regE_ge M r (by omega)
      have h0 : r ≠ 0 := by rintro rfl; simp at h
      have h1 : r ≠ 1 := by rintro rfl; simp at h
      simp only [Inline.layout, regs0, h0, h1, ite_false]
      split_ifs <;> first | rfl | omega
  · rw [stOf_out _ _ _ _ ht]
    simp only [Inline.layout]
    by_cases h0 : t.val = 0
    · simp [h0]
    · have h1 : t.val ≠ 1 := by
        intro h1; apply ht; exact ⟨0, Fin.ext (by rw [val_regE_lt M 0 (by decide)]; simp [h1])⟩
      have h2 : t.val ≠ 2 := by
        intro h2; apply ht; exact ⟨1, Fin.ext (by rw [val_regE_lt M 1 (by decide)]; simp [h2])⟩
      simp [h0, h1, h2]

end Tapes

end Foundations.ElGamalFK
