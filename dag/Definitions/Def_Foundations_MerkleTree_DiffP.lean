import Definitions.Def_Foundations_MerkleTree_ProveP

/-! # Bounded two-stream selection of the last pair of distinct hash inputs
The Merkle collision extractor makes one pass over two equal-length transcripts.
Tape 9 retains the most recent pair of distinct frames. Tape 3 starts at the
first transcript and tape 10 starts at the second.
-/
namespace Foundations.MerkleTree.MTP
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MTQ MTL GGMHM GlueP ElGamalM

def remember (n : ℕ) : Prog 42 :=
  .prim (.eq 12 13 14) ⨾ .ifBit 14 (nop 9)
    (.prim (.clear 9) ⨾ frmN 9 12 n ⨾ frmN 9 13 n) ⨾
    .prim (.clear 12) ⨾ .prim (.clear 13) ⨾ .prim (.clear 14)

def advance (n : ℕ) : Prog 42 :=
  rdN 12 3 39 (n+1) ⨾ rdN 13 10 39 (n+1) ⨾ remember n
def diffLoop (n : ℕ) : ℕ → Prog 42
  | 0 => nop 9
  | r+1 => advance n ⨾ diffLoop n r

def saved (x y old : List Bool) := if x = y then old else encodeTuple [x,y]

theorem run_remember (n : ℕ) (s : Store 42) (hx : (s 12).length ≤ n) (hy : (s 13).length ≤ n) :
    run (remember n) s = Function.update (Function.update (Function.update (Function.update s 9
      (saved (s 12) (s 13) (s 9))) 12 []) 13 []) 14 [] := by
  simp only [remember,run_seq,run_prim,Prim.apply,run_ifBit]
  by_cases he : s 12 = s 13
  · simp [he,saved,run_nop,Function.update_apply]; funext i; simp only [Function.update_apply]; split_ifs <;> simp_all
  · rw [if_neg (by simp [he])]
    rw [run_frmN (o := 9) (a := 12) (by decide) n _ (by simpa [Function.update_apply] using hx),
      run_frmN (o := 9) (a := 13) (by decide) n _ (by simpa [Function.update_apply] using hy)]
    funext i
    by_cases h1 : i = 9 <;> by_cases h2 : i = 12 <;> by_cases h3 : i = 13 <;> by_cases h4 : i = 14 <;>
      simp_all [saved,Function.update_apply,encodeTuple_cons,encodeTuple_nil]

def result (old : List Bool) (o : Option (List Bool × List Bool)) :=
  match o with | none => old | some (x,y) => encodeTuple [x,y]

theorem run_diffLoop (n : ℕ) (xs ys : List (List Bool)) (hlen : xs.length = ys.length)
    (hx : ∀ x ∈ xs, x.length ≤ n) (hy : ∀ y ∈ ys, y.length ≤ n)
    (s : Store 42) (tail : List Bool) (h3 : s 3 = encodeTuple xs ++ tail) (h10 : s 10 = encodeTuple ys)
    (h12 : s 12 = []) (h13 : s 13 = []) (h39 : s 39 = []) :
    run (diffLoop n xs.length) s 9 = result (s 9) (lastDiff xs ys) := by
  induction xs generalizing ys s with
  | nil => simp [diffLoop,run_nop,lastDiff,result]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have h1 := hx x (by simp); have h2 := hy y (by simp)
      simp only [List.length_cons,add_left_inj] at hlen
      simp only [List.length_cons,diffLoop,run_seq,advance]
      rw [run_rdN (o := 12) (x := 3) (d := 39) (by decide) (by decide) (by decide) x
        (encodeTuple xs++tail) _ _ (by simpa [encodeTuple_cons,List.append_assoc] using h3) h39 (by omega)]
      rw [run_rdN (o := 13) (x := 10) (d := 39) (by decide) (by decide) (by decide) y
        (encodeTuple ys) _ _ (by simpa [Function.update_apply,encodeTuple_cons] using h10)
        (by simpa [Function.update_apply] using h39) (by omega)]
      rw [run_remember n _ (by simpa [Function.update_apply,h12] using h1)
        (by simpa [Function.update_apply,h13] using h2)]
      rw [ih ys hlen (fun a ha => hx a (by simp [ha])) (fun a ha => hy a (by simp [ha])) _
        (by simp [Function.update_apply]) (by simp [Function.update_apply]) (by simp [Function.update_apply])
        (by simp [Function.update_apply]) (by simpa [Function.update_apply] using h39)]
      simp only [Function.update_apply] at *
      cases he : lastDiff xs ys with
      | none => by_cases heq : x=y <;> simp [lastDiff,result,saved,he,heq,h12,h13]
      | some v => simp [lastDiff,result,he]

def diffCore (n r : ℕ) : Prog 42 := .ifBit 1
  (.prim (.copy 10 3) ⨾ skipFrames n r ⨾ diffLoop n r ⨾ .prim (.copy 41 9)) (nop 41)

noncomputable def fin2MP (n r : ℕ) := parseM [1,2,3,4] (diffCore n r) (n+1) n

theorem lf_advance (n : ℕ) : (advance n).LoopFree :=
  ⟨lf_rdN ..,lf_rdN ..,trivial,⟨trivial,trivial,lf_frmN ..,lf_frmN ..⟩,trivial,trivial,trivial⟩
theorem cf_advance (n : ℕ) : (advance n).CoinFree := by
  have a := cf_rdN (12 : Fin 42) 3 39 (n+1); have b := cf_rdN (13 : Fin 42) 10 39 (n+1)
  have c := cf_frmN (9 : Fin 42) 12 n; have d := cf_frmN (9 : Fin 42) 13 n
  simp only [Prog.CoinFree] at *; simp [advance,remember,nop,Prog.coinFreeB, *]
theorem lf_diffLoop (n r : ℕ) : (diffLoop n r).LoopFree := by
  induction r with | zero => trivial | succ r ih => exact ⟨lf_advance _,ih⟩
theorem cf_diffLoop (n r : ℕ) : (diffLoop n r).CoinFree := by
  induction r with
  | zero => rfl
  | succ r ih => have h := cf_advance n; simp only [Prog.CoinFree] at *; simp [diffLoop,Prog.coinFreeB, *]
theorem lf_diffCore (n r : ℕ) : (diffCore n r).LoopFree :=
  ⟨⟨trivial,lf_skipFrames ..,lf_diffLoop ..,trivial⟩,trivial⟩
theorem cf_diffCore (n r : ℕ) : (diffCore n r).CoinFree := by
  have a := cf_diffLoop n r; have b := cf_skipFrames n r
  simp only [Prog.CoinFree] at *; simp [diffCore,Prog.coinFreeB,nop, *]
theorem pc_diffLoop (n r : ℕ) : (diffLoop n r).pcount ≤ 1+r*(40*(n+1)+10) := by
  induction r with
  | zero => simp [diffLoop,nop,pcount]
  | succ r ih =>
    rw [Nat.succ_mul r]
    simp only [diffLoop,advance,remember,nop,pcount,pcount_rdN,pcount_frmN]; omega
theorem cost_fin2MP (n r : ℕ) :
    (fin2MP n r).cost ≤ KM*(50*(n+1)+(r+1)*(50*(n+1)+20)+10)^2 := by
  apply (cost_parseM_le [1,2,3,4] (lf_diffCore n r) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  have := pc_diffLoop n r
  simp only [List.length_cons,List.length_nil,diffCore,nop,pcount,pc_skipFrames]; nlinarith

theorem run_fin2MP (n : ℕ) (b : Bool) (st ro : List Bool) (xs ys : List (List Bool))
    (he : xs.length = ys.length)
    (hn : (encodeTuple [[b],st,encodeTuple (xs++ys),ro]).length ≤ n) :
    (fin2MP n xs.length).run (encodeTuple [[b],st,encodeTuple (xs++ys),ro]) =
    PMF.pure (if b then result [] (lastDiff xs ys) else []) := by
  rw [fin2MP,run_parseM _ (by unfold Reserved; decide) _ (lf_diffCore ..) (cf_diffCore ..) _ _ _ rfl
    (fun x hx => by have hh := (word_le_tuple hx).trans hn; omega) hn]
  congr 1
  let S := ld ([1,2,3,4] : List (Fin 42)) [[b],st,encodeTuple (xs++ys),ro]
  change run (diffCore n xs.length) S 41 = _
  rw [diffCore,run_ifBit]
  have hs : S 3 = encodeTuple xs ++ encodeTuple ys := by simp [S,ld,updApp,Function.update_apply,tuple_append]
  have hw {w} (h : w ∈ xs++ys) : w.length ≤ n := (word_le_tuple h).trans
    ((word_le_tuple (w := encodeTuple (xs++ys)) (by simp)).trans hn)
  have hx (x) (h : x ∈ xs) := hw (List.mem_append_left ys h)
  have hy (x) (h : x ∈ ys) := hw (List.mem_append_right xs h)
  cases b with
  | false => simp [S,ld,updApp,Function.update_apply,run_nop]
  | true =>
    rw [if_pos (by rfl),run_seq,run_prim,run_seq,
      run_skipFrames n xs hx (encodeTuple ys) _ (by simpa [Prim.apply] using hs) (by rfl) (by rfl),
      run_seq,run_prim]
    change run (diffLoop n xs.length) _ 9 = _
    rw [run_diffLoop n xs ys he hx hy _ (encodeTuple ys) (by simpa [Prim.apply,Function.update_apply] using hs)
      (by simp) (by rfl) (by rfl) (by rfl)]
    rfl

end Foundations.MerkleTree.MTP
