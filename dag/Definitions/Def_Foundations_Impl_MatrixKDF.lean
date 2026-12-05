import Definitions.Def_Foundations_Impl_LeftoverKDF
import Definitions.Def_Foundations_DH_Machines
import CslibFrontier.Probability.BitString.LinearHash

/-!
# A binary matrix as an explicit public-seed extractor

This instance of Boneh–Shoup Theorem 8.11 hashes an arbitrary nonempty subset
of the n-bit words to m bits using a public m-by-n binary matrix. Five tapes
hold input, output, unused rows, the source word, and a temporary row result.
Each carry sweep computes suffix inner products. Its first bit is the row
digest. Rows are processed in order, writing the framed output incrementally.
-/

namespace Foundations.MatrixKDF
open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog Cslib.BitString Cslib.Probability
open scoped Prog

def dotOp : DigitOp := fun x y c => ((x && y) ^^ c, (x && y) ^^ c)

private theorem fold_xor (w : List Bool) (b : Bool) :
    w.foldl Bool.xor b = (b ^^ w.foldl Bool.xor false) := by
  induction w generalizing b with
  | nil => simp
  | cons h t ih =>
    simp only [List.foldl_cons]
    rw [ih (b ^^ h), ih (false ^^ h)]
    simp

private theorem dot_cons (a b : Bool) (u v : List Bool) :
    listDot (a :: u) (b :: v) = ((a && b) ^^ listDot u v) := by
  simp [listDot, fold_xor _ (a && b)]

private theorem carry_dot (u v : List Bool) :
    (carryOp dotOp u v).1 = listDot u v ∧
    ((carryOp dotOp u v).2).headD false = listDot u v := by
  induction u generalizing v with
  | nil => simp [carryOp]
  | cons a u ih =>
    cases v with
    | nil => simp [carryOp, dotOp, (ih []).1]
    | cons b v => simp [carryOp, dotOp, (ih v).1, dot_cons]

/-- Produce one framed output bit, then discard the consumed matrix row. -/
def row (n : ℕ) : Prog 5 :=
  .prim (.copy 4 3) ⨾ .prim (.carry dotOp 4 2) ⨾ .prim (.snoc 1 true) ⨾
  .ifBit 4 (.prim (.snoc 1 true)) (.prim (.snoc 1 false)) ⨾ NumberKit.dropN 2 n

def rows (n : ℕ) : ℕ → Prog 5
  | 0 => .prim (.snoc 1 false)
  | m+1 => row n ⨾ rows n m

private theorem row_run (n : ℕ) (s : Store 5) :
    let t := run (row n) s
    t 1 = s 1 ++ [true, listDot (s 3) (s 2)] ∧
    t 2 = (s 2).drop n ∧ t 3 = s 3 := by
  simp only [row, run_seq, run_prim, run_ifBit]
  split_ifs with h
  all_goals simp_all [Prim.apply, hd, NumberKit.run_dropN]
  all_goals exact (carry_dot (s 3) (s 2)).2.symm.trans (by simpa only [List.headD_eq_head?_getD] using h)

private theorem dot_append (u v tail : List Bool) (h : u.length = v.length) :
    listDot u (v ++ tail) = listDot v u := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v => simp [dot_cons, ih v (by simpa using h), Bool.and_comm]

private theorem rows_run (n m : ℕ) (s : Store 5)
    (hsrc : (s 3).length = n) (hseed : (s 2).length = m*n) :
    run (rows n m) s 1 = s 1 ++ MultiTapeTM.frame (LinearHash.wordHash m (s 2) (s 3)) := by
  induction m generalizing s with
  | zero => simp [rows, run_prim, Prim.apply, LinearHash.wordHash, listRows]
  | succ m ih =>
    let t := run (row n) s
    obtain ⟨ho, hr, hy⟩ := row_run n s
    have hn : n ≤ (s 2).length := by rw [hseed, Nat.succ_mul]; omega
    let u := (s 2).take n
    let v := (s 2).drop n
    have hu : u.length = n := by simp [u, Nat.min_eq_left hn]
    have hv : v.length = m*n := by simp [v, hseed, Nat.succ_mul]
    have he : u ++ v = s 2 := List.take_append_drop ..
    rw [rows, run_seq, ih _ ((congrArg List.length hy).trans hsrc) ((congrArg List.length hr).trans hv), ho, hr, hy]
    have hdot := dot_append (s 3) u v (hsrc.trans hu.symm)
    rw [he] at hdot
    conv_rhs => rw [← he]
    simp only [LinearHash.wordHash, hsrc, listRows_succ_append m n hu, List.map_cons,
      Prog.frame_cons, hdot, List.append_assoc, List.cons_append, List.nil_append]
    rfl

def program (pw n m : ℕ) : Prog 5 :=
  NumberKit.dropN 0 (2*pw+1) ⨾ DHM.unframeN 2 0 (m*n) ⨾ DHM.unframeN 3 0 n ⨾ rows n m

theorem program_run (pw x y : List Bool) (n m : ℕ) (hx : x.length = m*n) (hy : y.length = n) :
    run (program pw.length n m) (inputStore 0 (encodeTuple [pw,x,y])) 1 =
      encodeTuple [LinearHash.wordHash m x y] := by
  let s := inputStore (0 : Fin 5) (encodeTuple [pw,x,y])
  have h0 : (s 0).drop (2*pw.length+1) = encodeTuple [x,y] := by
    change (MultiTapeTM.frame pw ++ encodeTuple [x,y]).drop _ = _
    rw [← Prog.length_frame pw, List.drop_left]
  let t := Function.update s 0 (encodeTuple [x,y])
  have rx := DHM.run_unframeN (o := (2 : Fin 5)) (x := 0) (by decide) x (encodeTuple [y]) t
    (by simp [t, Prog.encodeTuple_cons])
  let u := Function.update (Function.update t 2 (t 2 ++ x)) 0 (encodeTuple [y])
  have ry := DHM.run_unframeN (o := (3 : Fin 5)) (x := 0) (by decide) y [] u
    (by simp [u, Prog.encodeTuple_single])
  rw [hx] at rx
  rw [hy] at ry
  change run (program pw.length n m) s 1 = _
  rw [program, run_seq, NumberKit.run_dropN, h0, run_seq, rx, run_seq, ry, rows_run]
  all_goals simp [u,t,s,inputStore,hx,hy,Prog.encodeTuple_single]

private theorem rows_lf (n : ℕ) : ∀ m, (rows n m).LoopFree
  | 0 => trivial
  | m+1 => ⟨⟨trivial,trivial,trivial,⟨trivial,trivial⟩,DHM.lf_dropN _ _⟩,rows_lf n m⟩

private theorem rows_cf (n : ℕ) : ∀ m, (rows n m).CoinFree
  | 0 => rfl
  | m+1 => by
    have h := NumberKit.coinFree_dropN (2 : Fin 5) n
    simpa [rows,row,Prog.CoinFree,Prog.coinFreeB,h,Prog.CoinFree] using
      (show (NumberKit.dropN (2 : Fin 5) n).CoinFree ∧ (rows n m).CoinFree from ⟨h,rows_cf n m⟩)

private theorem rows_wf (n : ℕ) : ∀ m, (rows n m).WF
  | 0 => trivial
  | m+1 => ⟨⟨trivial,trivial,trivial,⟨trivial,trivial⟩,NumberKit.wf_dropN _ _⟩,rows_wf n m⟩

def count (pw n m : ℕ) := (2*pw+2) + (3*(m*n)+1) + (3*n+1) + (m*(n+7)+1)

private theorem rows_count (n m : ℕ) : pcount (rows n m) = m*(n+7)+1 := by
  induction m with
  | zero => simp [rows,pcount]
  | succ m ih => simp [rows,row,pcount,DHM.pcount_dropN,ih]; ring

theorem program_count (pw n m : ℕ) : pcount (program pw n m) = count pw n m := by
  simp [program,pcount,DHM.pcount_dropN,DHM.pcount_unframeN,rows_count,count]; ring

private theorem program_lf (pw n m : ℕ) : (program pw n m).LoopFree :=
  ⟨DHM.lf_dropN _ _,DHM.lf_unframeN _ _ _,DHM.lf_unframeN _ _ _,rows_lf n m⟩

def inputLen (pw n m : ℕ) := 2*(pw+m*n+n)+3

def clock (pw n m : ℕ) :=
  let L := inputLen pw n m
  let C := count pw n m
  (2*L+2) + C*(2*(L+C)+5) + (2*(L+C)+2)

theorem timeBound (pw n m : ℕ) :
    (XProg.prog (program pw n m)).totalTimeT 0 1 (inputLen pw n m) ≤ clock pw n m := by
  apply Kit.totalTimeT_le
  apply Kit.xubp_prog
  intro ℓ h
  refine ⟨?_, fun i => ?_⟩
  · simpa only [program_count] using timeBoundT_le_pcount _ (program_lf pw n m) ℓ h
  · exact ((lenBoundT_mono _ h i).trans (lenBoundT_const_le _ _ i)).trans
      (by simpa only [program_count] using lenBound_le_pcount _ (program_lf pw n m) _)

/-- All public matrices encoded as words. The source may be any nonempty subset of n-bit words. -/
def words (n : ℕ) : Finset (List Bool) := Finset.univ.image (List.ofFn (n := n) (α := Bool))

theorem mem_words {n : ℕ} {w : List Bool} : w ∈ words n ↔ w.length = n := by
  constructor
  · intro hw
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
    simp
  · intro h
    exact Finset.mem_image.mpr ⟨ofList n w, Finset.mem_univ _, ofFn_ofList h⟩

def wordsEquiv (n : ℕ) : words n ≃ BitString n where
  toFun x := ofList n x.val
  invFun v := ⟨List.ofFn v, mem_words.mpr List.length_ofFn⟩
  left_inv w := Subtype.ext (ofFn_ofList (mem_words.mp w.property))
  right_inv v := ofList_ofFn v

variable (sec n m : ℕ) (Y : Finset (List Bool)) (hne : Y.Nonempty)
    (hlen : ∀ y ∈ Y, y.length = n)

def params : KDF.Params where
  secBits := sec
  zLen := m
  xSet := words (m*n)
  xSet_nonempty := ⟨List.replicate (m*n) false, mem_words.mpr (by simp)⟩
  ySet := Y
  ySet_nonempty := hne


def hash : LeftoverKDF.Hash (params sec n m Y hne) := fun x y =>
  LinearHash.hash (block ((wordsEquiv (m*n)) x)) (ofList n y.val)

include hlen in
theorem universal : IsTwoUniversal (Probability.PMF.uniformOfFintype (params sec n m Y hne).xSet)
    (hash sec n m Y hne) := by
  have hh := LinearHash.isTwoUniversal_flat n m
  have hi : Function.Injective (fun y : Y => ofList n y.val) := by
    intro a b h
    apply Subtype.ext
    simpa only [ofFn_ofList (hlen a a.property), ofFn_ofList (hlen b b.property)] using
      congrArg List.ofFn h
  apply IsUniversalHash.precompose (encode := fun y : Y => ofList n y.val) _ hi
  apply IsUniversalHash.precompose_seed (hash := fun (s : BitString (m*n)) => LinearHash.hash (block (m := m) (k := n) s)) _ (wordsEquiv (m*n))
  let : Nonempty (words (m*n)) := ⟨(wordsEquiv (m*n)).symm (fun _ => false)⟩
  change IsTwoUniversal ((Probability.PMF.uniformOfFintype (words (m*n))).map (wordsEquiv (m*n))) (fun s => LinearHash.hash (block (m := m) (k := n) s))
  rw [Probability.PMF.uniformOfFintype_map_equiv (wordsEquiv (m*n))]
  exact hh

def evaluator : LeftoverKDF.Evaluator (params sec n m Y hne) (hash sec n m Y hne) where
  tapes := 5
  prog := .prog (program (KDF.paramsWord (params sec n m Y hne)).length n m)
  input := 0
  output := 1
  maxInput := inputLen (KDF.paramsWord (params sec n m Y hne)).length n m
  clock := clock (KDF.paramsWord (params sec n m Y hne)).length n m
  wf := ⟨NumberKit.wf_dropN _ _,DHM.wf_unframeN _ _ _,DHM.wf_unframeN _ _ _,rows_wf n m⟩
  cf := by
    have h₁ := NumberKit.coinFree_dropN (0 : Fin 5) (2*(KDF.paramsWord (params sec n m Y hne)).length+1)
    have h₂ := DHM.cf_unframeN (2 : Fin 5) 0 (m*n)
    have h₃ := DHM.cf_unframeN (3 : Fin 5) 0 n
    simpa [program,XProg.CoinFree,XProg.coinFreeB,Prog.CoinFree,Prog.coinFreeB] using
      (show _ ∧ _ ∧ _ ∧ _ from ⟨h₁,h₂,h₃,rows_cf n m⟩)
  timeBound := timeBound _ n m
  fits x y := by
    have hx : x.val.length = m*n := mem_words.mp x.property
    have hy := hlen y y.property
    simp [Prog.encodeTuple_cons,Prog.encodeTuple_nil,Prog.length_frame,hx,hy,inputLen]
    omega
  computes x y := by
    have hy := hlen y y.property
    have hr := program_run (KDF.paramsWord (params sec n m Y hne)) x y n m (mem_words.mp x.property) hy
    have hw := LinearHash.wordHash_eq_ofFn (m := m) x.val (ofList n y.val)
    rw [ofFn_ofList hy] at hw
    exact hr.trans (congrArg (fun w => encodeTuple [w]) hw)

/-- A polynomial bound using only lengths and fixed numerical constants. -/
def bound (pw n m : ℕ) :=
  let states := 60 * count pw n m + 4
  clock pw n m + 6 * states * 3^5 * (24 + states)

theorem cost_le : LeftoverKDF.cost (evaluator sec n m Y hne hlen) ≤
    bound (KDF.paramsWord (params sec n m Y hne)).length n m := by
  let pw := (KDF.paramsWord (params sec n m Y hne)).length
  let s := (program pw n m).size + 4
  have h := DHM.size_le_of_loopFree (program_lf pw n m)
  rw [program_count] at h
  have hs : s ≤ 60 * count pw n m + 4 := by dsimp [s]; omega
  have ht : Nat.size s ≤ s := Nat.size_le.mpr Nat.lt_two_pow_self
  change clock pw n m + 6 * s * 3^5 * (24 + Nat.size s) ≤ _
  change clock pw n m + 6 * s * 3^5 * (24 + Nat.size s) ≤ clock pw n m +
    6 * (60 * count pw n m + 4) * 3^5 * (24 + (60 * count pw n m + 4))
  gcongr <;> first | exact hs | exact ht.trans hs

noncomputable def submission (R : Registry) : Submission (KDF (params sec n m Y hne)) R where
  impl := LeftoverKDF.impl (evaluator sec n m Y hne hlen)
  deps _ := []
  N := bound (KDF.paramsWord (params sec n m Y hne)).length n m

end Foundations.MatrixKDF
