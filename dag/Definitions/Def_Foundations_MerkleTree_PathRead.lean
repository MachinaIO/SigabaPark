import Definitions.Def_Foundations_MerkleTree_HashP

/-! # Reading the siblings of a Merkle authentication path
The public tree shape and position determine a list of post-order indices.
Each selected frame is read by a bounded tape program. The descriptions contain
indices and counters, independently of the contents of the digests.
-/
namespace Foundations.MerkleTree.MTP
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MTS GGMHM GlueP ElGamalM

/-- Drop j frames from tape 10, discarding each decoded word. -/
def skipFrames (n : ℕ) : ℕ → Prog 42
  | 0 => nop 10
  | j+1 => rdN 11 10 39 (n+1) ⨾ .prim (.clear 11) ⨾ skipFrames n j

theorem run_skipFrames (n : ℕ) (xs : List (List Bool)) (h : ∀ w ∈ xs, w.length ≤ n)
    (tail : List Bool) (s : Store 42) (h10 : s 10 = encodeTuple xs ++ tail)
    (h11 : s 11 = []) (h39 : s 39 = []) :
    run (skipFrames n xs.length) s = Function.update s 10 tail := by
  induction xs generalizing s with
  | nil =>
    simp [encodeTuple_nil] at h10
    simp [skipFrames,run_nop,← h10,Function.update_eq_self]
  | cons w xs ih =>
    rw [List.length_cons,skipFrames,run_seq,run_rdN (o := 11) (x := 10) (d := 39)
      (by decide) (by decide) (by decide) w (encodeTuple xs++tail) _ _
      (by simpa [encodeTuple_cons,List.append_assoc] using h10) h39 (by have := h w (by simp); omega)]
    rw [run_seq,run_prim]
    have e : Function.update s 11 [] = s := h11 ▸ Function.update_eq_self ..
    have huu (v : List Bool) : Function.update (Function.update (Function.update s 11 v) 10
        (encodeTuple xs++tail)) 11 [] = Function.update s 10 (encodeTuple xs++tail) := by
      funext i; by_cases h1 : i=10 <;> by_cases h2 : i=11 <;> simp_all [Function.update_apply]
    simp only [Prim.apply,huu]
    rw [ih (fun w hw => h w (by simp [hw])) _ (by simp) (by simpa using h11) (by simpa using h39)]
    simp [Function.update_idem]

theorem tuple_append (xs ys : List (List Bool)) :
    encodeTuple (xs++ys) = encodeTuple xs ++ encodeTuple ys := by
  induction xs with
  | nil => simp [encodeTuple_nil]
  | cons x xs ih => simp [encodeTuple_cons,ih,List.append_assoc]

def readAt (n j : ℕ) : Prog 42 :=
  .prim (.copy 10 4) ⨾ skipFrames n j ⨾ rdN 11 10 39 (n+1) ⨾
    frmN 9 11 n ⨾ .prim (.clear 10)

theorem run_readAt (n : ℕ) (pre : List (List Bool)) (w : List Bool) (after : List (List Bool))
    (s : Store 42) (hs : s 4 = encodeTuple (pre++w::after))
    (hp : ∀ a ∈ pre, a.length ≤ n) (hw : w.length ≤ n)
    (h10 : s 10 = []) (h11 : s 11 = []) (h39 : s 39 = []) :
    run (readAt n pre.length) s = Function.update s 9 (s 9 ++ MultiTapeTM.frame w) := by
  simp only [readAt,run_seq,run_prim,Prim.apply]
  rw [run_skipFrames n pre hp (encodeTuple (w::after)) _
    (by simp [hs,tuple_append]) (by simpa using h11) (by simpa using h39)]
  rw [run_rdN (o := 11) (x := 10) (d := 39) (by decide) (by decide) (by decide) w (encodeTuple after)
    _ _ (by simp [encodeTuple_cons]) (by simpa using h39) (by omega)]
  rw [run_frmN (o := 9) (a := 11) (by decide) n _ (by simpa [Function.update_apply,h11] using hw)]
  funext i; by_cases h1 : i=10 <;> by_cases h2 : i=11 <;> by_cases h3 : i=9 <;>
    simp_all [Function.update_apply]

def selectPath {α : Type} (default : α) : ℕ → ℕ → List α → List α
  | 0,_,_ => []
  | d+1,j,l =>
    let left := l.take (2^(d+1)-1)
    let right := (l.drop (2^(d+1)-1)).take (2^(d+1)-1)
    if j < 2^d then selectPath default d j left ++ [right.getLastD default]
    else selectPath default d (j-2^d) right ++ [left.getLastD default]

theorem selectPath_map {α β : Type} (v : α) (g : α → β) (d j : ℕ) (l : List α) :
    (selectPath v d j l).map g = selectPath (g v) d j (l.map g) := by
  induction d generalizing j l with
  | zero => rfl
  | succ d ih =>
    simp only [selectPath,← List.map_take,← List.map_drop]
    split <;> simp only [List.map_append,List.map_cons,List.map_nil,ih,List.getLastD_map]

theorem selectPath_words (d j : ℕ) (l : List (List Bool)) : selectPath [] d j l = pathPO d j l := by
  induction d generalizing j l with
  | zero => rfl
  | succ d ih => simp [selectPath,pathPO,ih]

theorem selectPath_length {α : Type} (v : α) (d j : ℕ) (l : List α) :
    (selectPath v d j l).length = d := by
  induction d generalizing j l with
  | zero => rfl
  | succ d ih => simp only [selectPath]; split <;> simp [ih]

theorem selectPath_all {α : Type} (v : α) (P : α → Prop) (hv : P v) (d j : ℕ) (l : List α)
    (hl : ∀ x ∈ l, P x) : ∀ x ∈ selectPath v d j l, P x := by
  have last (l : List α) (h : ∀ x ∈ l, P x) : P (l.getLastD v) := by
    cases l with
    | nil => exact hv
    | cons a as => exact h _ (by simpa [List.getLastD] using List.getLast_mem (l := a::as) (by simp))
  induction d generalizing j l with
  | zero => simp [selectPath]
  | succ d ih =>
    have h1 : ∀ x ∈ l.take (2^(d+1)-1), P x := fun x hx => hl x (List.mem_of_mem_take hx)
    have h2 : ∀ x ∈ (l.drop (2^(d+1)-1)).take (2^(d+1)-1), P x :=
      fun x hx => hl x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
    simp only [selectPath]; split <;> intro x hx <;> simp only [List.mem_append,List.mem_singleton] at hx
    · rcases hx with hx|rfl; exacts [ih _ _ h1 x hx,last _ h2]
    · rcases hx with hx|rfl; exacts [ih _ _ h2 x hx,last _ h1]

def slots (d j N : ℕ) := selectPath none d j ((List.range N).map some)

def extractFrames (n : ℕ) : List (Option ℕ) → Prog 42
  | [] => nop 9
  | none::is => .prim (.snoc 9 false) ⨾ extractFrames n is
  | (some j)::is => readAt n j ⨾ extractFrames n is

def lookup (l : List (List Bool)) : Option ℕ → List Bool
  | none => []
  | some j => l.getD j []

theorem run_extractFrames (n : ℕ) (l : List (List Bool)) (hsz : ∀ w ∈ l, w.length ≤ n)
    (is : List (Option ℕ)) (hidx : ∀ j, some j ∈ is → j < l.length) (s : Store 42)
    (hs : s 4 = encodeTuple l) (h10 : s 10 = []) (h11 : s 11 = []) (h39 : s 39 = []) :
    run (extractFrames n is) s = Function.update s 9 (s 9 ++ encodeTuple (is.map (lookup l))) := by
  induction is generalizing s with
  | nil => simp [extractFrames,run_nop,encodeTuple_nil,Function.update_eq_self]
  | cons v is ih =>
    have ht j hj := hidx j (List.mem_cons_of_mem v hj)
    cases v with
    | none =>
      rw [extractFrames,run_seq,run_prim,ih ht _ (by simpa [Prim.apply] using hs)
        (by simpa [Prim.apply] using h10) (by simpa [Prim.apply] using h11) (by simpa [Prim.apply] using h39)]
      simp [Prim.apply,lookup,encodeTuple_cons,Function.update_idem,MultiTapeTM.frame]
    | some j =>
      have hj := hidx j (by simp)
      let w := l[j]
      have e : l = l.take j ++ w :: l.drop (j+1) := by simp [w]
      have ep : (l.take j).length = j := by simp; omega
      have hh := run_readAt n (l.take j) w (l.drop (j+1)) s (by rw [← e]; exact hs)
        (fun a ha => hsz a (List.mem_of_mem_take ha)) (hsz w (List.getElem_mem ..)) h10 h11 h39
      rw [ep] at hh
      rw [extractFrames,run_seq,hh,ih ht _ (by simpa using hs) (by simpa using h10)
        (by simpa using h11) (by simpa using h39)]
      simp [lookup,encodeTuple_cons,List.getD_eq_getElem?_getD,hj,w,Function.update_idem,List.append_assoc]

theorem slots_law (d j : ℕ) (l : List (List Bool)) :
    (slots d j l.length).map (lookup l) = pathPO d j l := by
  rw [slots,selectPath_map]
  have h : ((List.range l.length).map some).map (lookup l) = l := by
    apply List.ext_getElem
    · simp
    · intro i hi hi
      simp [lookup,List.getD_eq_getElem?_getD,hi]
  rw [h]; exact selectPath_words d j l

theorem slots_lt (d j N : ℕ) : ∀ t, some t ∈ slots d j N → t < N := by
  have h := selectPath_all (none : Option ℕ) (fun o => ∀ t, o = some t → t < N)
    (by simp) d j ((List.range N).map some) (by simp)
  intro t ht; exact h _ ht t rfl

end Foundations.MerkleTree.MTP
