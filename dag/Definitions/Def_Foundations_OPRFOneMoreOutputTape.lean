import Definitions.Def_Foundations_OPRFOneMoreNativePorts
import Definitions.Def_Foundations_FSCacheTape

/-! # Online output assembly for the §11.6.3 one-more DH reduction

The target retains a framed list of proposed (zero-based challenge index, group
word) pairs. It adds one row on a fresh second-hash query. Issuing a later
challenge leaves previously emitted rows valid. The scorer parses the tape
output before passing the resulting set to the one-more DH winning predicate. -/
namespace Foundations.OPRFOneMoreOutputTape
open SigabaNeo Cslib Turing ROM OPRFOneMoreClient OPRFOneMoreTapeView
open SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM GlueP ElGamalM
variable {G Y : Type} [DecidableEq G]

def row (C : Codec G Y) (z : ℕ × G) := encodeTuple [unary z.1,C.group z.2]
def rows (s : Cache Word G Y) := s.second.map fun e => assign s e.1
def output (C : Codec G Y) (s : Cache Word G Y) := encodeTuple ((rows s).map (row C))

noncomputable def readRow (C : Codec G Y) (w : Word) : Option (ℕ × G) := do
  let [i,g] ← decodeArgs 2 w | none
  if i=unary i.length then return (i.length,← C.parse g) else none

noncomputable def readOutput (C : Codec G Y) (w : Word) : Option (Finset (ℕ × G)) := do
  let xs ← decodeBy ⟨encodeTuple,encodeTuple_injective⟩ w
  return (← xs.mapM (readRow C)).toFinset

theorem read_row (C : Codec G Y) (z : ℕ × G) : readRow C (row C z)=some z := by
  rcases z with ⟨i,g⟩
  have dec := CPACipher.decodeArgs_encodeTuple [unary i,C.group g]
  unfold readRow row
  dsimp only
  rw [show decodeArgs 2 (encodeTuple [unary i,C.group g])=_ from dec]
  simp [unary,C.groupLaw]

theorem reads (C : Codec G Y) (s : Cache Word G Y) : readOutput C (output C s)=some (pairs s) := by
  let e : List Word ↪ Word := ⟨encodeTuple,encodeTuple_injective⟩
  let ls := (rows s).map (row C)
  have dec : decodeBy e (e ls) = some ls := by
    unfold decodeBy
    split
    · rename_i h
      exact congrArg some (e.injective (Classical.choose_spec h))
    · rename_i h
      exact False.elim (h ⟨ls,rfl⟩)
  change (decodeBy e (e ls)).bind _ = _
  rw [dec]
  have readAll (xs : List (ℕ × G)) : (xs.map (row C)).mapM (readRow C) = some xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.mapM_cons,read_row,ih]
  simp only [Option.bind_some,ls,readAll]
  rfl

theorem old_rows (C : Codec G Y) (s : Cache Word G Y) (cover : Covered s) (x : Word) (v : G) :
    output C (putFirst s x v)=output C s := by
  letI : BEq Word := instBEqOfDecidableEq
  unfold output rows
  congr 2
  apply List.map_congr_left
  intro e he
  have mem := cover e he
  simp only [assign,inputs,putFirst,List.map_append,List.map_cons,List.map_nil]
  congr 1
  apply List.idxOf_append_of_mem
  exact mem

def journal (n : ℕ) : Prog 42 :=
  frmL 3 n [1,2] ⨾ frmL 41 (4*n+3) [3] ⨾ mvL 41 4 n

theorem shape (n : ℕ) : (journal n).LoopFree ∧ (journal n).CoinFree := by
  exact ⟨⟨lf_frmL ..,lf_frmL ..,lf_mvL ..⟩,EtMR.cf_seq2 (cf_frmL ..) (EtMR.cf_seq2 (cf_frmL ..) (cf_mvL ..))⟩

noncomputable def machine (n : ℕ) := parseM [1,2,4] (journal n) (8*n+8) (8*n+8)

theorem append_row (n : ℕ) (i g out : Word) (hi : i.length≤n) (hg : g.length≤n) (ho : out.length≤n) :
    (machine n).run (encodeTuple [i,g,out]) =
      PMF.pure (MultiTapeTM.frame (encodeTuple [i,g]) ++ out) := by
  rw [machine,run_parseM _ (by unfold Reserved; decide) _ (shape n).1 (shape n).2 _ _ _ rfl
    (by intro w h; simp at h; rcases h with rfl|rfl|rfl <;> omega)
    (by simp [encodeTuple_cons,encodeTuple_nil];omega)]
  apply congrArg PMF.pure
  simp only [journal,run_seq]
  rw [run_frmL_full _ _ [1,2] _ (by decide) (by decide) (by
    intro j h; simp at h; rcases h with rfl|rfl <;> assumption)]
  rw [run_frmL_full _ _ [3] _ (by decide) (by decide) (by
    intro j h; simp at h; subst j
    simp [ld,updApp,Function.update_apply,encodeTuple_cons,encodeTuple_nil];omega)]
  rw [run_mvL (by decide)]
  simp [clrL,ld,updApp,Function.update_apply,encodeTuple_cons,encodeTuple_nil,List.take_of_length_le ho]

theorem fresh_output (C : Codec G Y) (s : Cache Word G Y) (x : Word) (g : G) (y : Y)
    (n : ℕ) (idx : (unary (assign s (x,g)).1).length≤n) (hg : (C.group g).length≤n)
    (ho : (output C s).length≤n) :
    (machine n).run (encodeTuple [unary (assign s (x,g)).1,C.group g,output C s]) =
      PMF.pure (output C (putSecond s x g y)) := by
  rw [append_row n _ _ _ idx hg ho]
  rfl

theorem cost (n : ℕ) : (machine n).cost≤KM*(300*(n+1))^2 := by
  apply (cost_parseM_le _ (shape n).1 _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  simp [journal,pcount,pcount_frmL,pcount_mvL];omega

end Foundations.OPRFOneMoreOutputTape
