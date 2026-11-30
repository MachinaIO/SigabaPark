import Definitions.Def_Foundations_CramerShoup_Pipeline

/-! # Reading operands from saved tuples

A fixed operand index compiles to a sequence of frame reads. Each instruction
appends a framed operand and restores its scratch registers. A group operation
can thus prepend a computed field while preserving the complete tuple.
-/

namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.SchnorrM Foundations.DHM ElGamalM

abbrev Operand := Sum ℕ (List Bool)

def operand (o : Operand) (xs : List (List Bool)) := o.elim (fun i => xs.getD i []) id

namespace Select
variable {n : ℕ}

def fetch : ℕ → Route n
  | 0 => Route.read 4 3
  | i+1 => (Route.read 4 3).seq ((Route.clear 4).seq (fetch i))

theorem weight_fetch (i : ℕ) : (fetch (n := n) i).weight = 9*i+8 := by
  induction i <;> simp_all [fetch,Route.seq,Route.read,Route.clear]; omega

theorem run_fetch (s : Store 42) (pre : List (List Bool)) (x : List Bool) (rest : List (List Bool))
    (hi : s 3 = encodeTuple (pre ++ x::rest)) (h4 : s 4 = []) (h41 : s 41 = [])
    (hl : ∀ w ∈ pre, w.length < n) (hx : x.length < n) :
    run (fetch (n := n) pre.length).prog s =
      Function.update (Function.update s 4 x) 3 (encodeTuple rest) := by
  induction pre generalizing s with
  | nil =>
    exact Route.run_read (by decide) (by decide) (by decide) _ _ _
      (by simpa [Prog.encodeTuple_cons] using hi) h4 h41 hx
  | cons a pre ih =>
    simp only [List.length_cons,fetch,Route.seq,run_seq,Route.clear,run_prim,Prim.apply]
    rw [Route.run_read (by decide) (by decide) (by decide) s a (encodeTuple (pre ++ x::rest))
      (by simpa [Prog.encodeTuple_cons] using hi) h4 h41 (hl a (by simp))]
    rw [ih _ (by simp) (by simp) (by simp [h41]) (by intro w hw; exact hl w (by simp [hw]))]
    funext j
    by_cases h : j = 3 <;> by_cases h' : j = 4 <;> subst_vars <;> simp_all

def one : Operand → Route n
  | .inl i => (Route.copy 3 0).seq ((fetch i).seq ((Route.write 1 4).seq (Route.clear 3)))
  | .inr v => (Route.literal 4 v).seq (Route.write 1 4)

def opWeight : Operand → ℕ
  | .inl i => 9*i+15
  | .inr _ => 6

theorem weight_one (o : Operand) : (one (n := n) o).weight = opWeight o := by
  cases o <;> simp [one,opWeight,Route.seq,Route.write,Route.clear,Route.copy,Route.literal,weight_fetch]; omega

def Good (xs : List (List Bool)) (n : ℕ) (o : Operand) : Prop :=
  o.elim (fun i => i < xs.length) (fun w => w.length < n)

theorem run_one (s : Store 42) (xs : List (List Bool)) (o : Operand)
    (h0 : s 0 = encodeTuple xs) (h3 : s 3 = []) (h4 : s 4 = []) (h41 : s 41 = [])
    (hs : ∀ w ∈ xs, w.length < n) (ho : Good xs n o) :
    run (one (n := n) o).prog s = Function.update s 1 (s 1 ++ MultiTapeTM.frame (operand o xs)) := by
  cases o with
  | inr v =>
    change v.length < n at ho
    rw [one,Route.seq,run_seq,Route.run_literal _ _ _ ho.le h4,
      Route.run_write (by decide) _ (s 1) v (by simp) (by simp) ho.le]
    funext j
    by_cases h : j = 1 <;> by_cases h' : j = 4 <;> subst_vars <;> simp_all [operand]
  | inl i =>
    change i < xs.length at ho
    let pre := xs.take i
    let v := xs[i]
    let post := xs.drop (i+1)
    have he : pre ++ v::post = xs := by
      rw [show v::post = xs.drop i by exact (List.drop_eq_getElem_cons ho).symm, List.take_append_drop]
    have hp : pre.length = i := by simp [pre,Nat.min_eq_left ho.le]
    have hv : v.length < n := hs _ (List.getElem_mem ..)
    have hg : xs.getD i [] = v := by simp [List.getD, List.getElem?_eq_getElem ho,v]
    rw [one,Route.seq,run_seq,Route.run_copy _ _ s h0]
    simp only [Route.seq,run_seq,Route.clear,run_prim,Prim.apply]
    rw [← hp, run_fetch _ pre v post (by simp [he]) (by simp [h4]) (by simp [h41])
      (by intro w hw; apply hs w; rw [← he]; simp [hw]) hv,
      Route.run_write (by decide) _ (s 1) v (by simp) (by simp) hv.le]
    funext j
    by_cases h : j = 1 <;> by_cases h' : j = 4 <;> by_cases h'' : j = 3 <;> subst_vars <;>
      simp_all [operand]

end Select

variable (C : CramerShoup.Comp)

def saveTail : Route (Nb C) where
  prog := NumberKit.moveN 1 0 (nn C)
  loops := ElG.lf_moveN _ _ _
  coins := NumberKit.coinFree_moveN _ _ _
  weight := 128
  count := by rw [ElG.pcount_moveN,nn]; omega

def operands (a b e : Operand) : Route (Nb C) :=
  (Select.one a).seq ((Select.one b).seq ((Select.one e).seq (saveTail C)))

def Fits (C : CramerShoup.Comp) (xs : List (List Bool)) : Prop :=
  ∀ w ∈ xs, w.length ≤ 16*Sz C

theorem fits_cons {x : List Bool} {xs : List (List Bool)} (h : x.length ≤ 16*Sz C) (hs : Fits C xs) :
    Fits C (x::xs) := by intro w hw; rcases List.mem_cons.mp hw with rfl|hw; exact h; exact hs _ hw

theorem fits_lt {xs : List (List Bool)} (h : Fits C xs) : ∀ w ∈ xs, w.length < Nb C := by
  intro w hw; have := h w hw; have := width_le_Sz C; unfold Nb; omega

theorem fits_input {xs : List (List Bool)} (h : Fits C xs) (hl : xs.length ≤ 64) :
    (encodeTuple xs).length ≤ nn C := by
  have hh : (encodeTuple xs).length ≤ xs.length*(32*Sz C+1) := by
    clear hl
    induction xs with
    | nil => simp [Prog.encodeTuple_nil]
    | cons v vs ih =>
      have hv := h v (by simp)
      have ht := ih (fun w hw => h w (by simp [hw]))
      simp only [Prog.encodeTuple_cons,List.length_append,Prog.length_frame,List.length_cons]
      rw [Nat.succ_mul vs.length (32*Sz C+1)]; omega
  have hm := Nat.mul_le_mul_right (32*Sz C+1) hl
  have := width_le_Sz C; unfold nn Nb; omega

set_option maxRecDepth 8192 in
theorem run_operands (a b e : Operand) (xs : List (List Bool)) (hs : Fits C xs) (hl : xs.length ≤ 64)
    (ha : Select.Good xs (Nb C) a) (hb : Select.Good xs (Nb C) b) (he : Select.Good xs (Nb C) e) :
    ((operands C a b e).machine C).run (encodeTuple xs) =
      PMF.pure (encodeTuple (operand a xs::operand b xs::operand e xs::xs)) := by
  have hx := fits_input C hs hl
  rw [Route.run_machine_le C _ hx]
  let s := inputStore (0 : Fin 42) (encodeTuple xs)
  change PMF.pure (run _ s 1) = _
  simp only [operands,Route.seq,run_seq]
  have h0 : s 0 = encodeTuple xs := by simp [s,inputStore]
  have h3 : s 3 = [] := by simp [s,inputStore]
  have h4 : s 4 = [] := by simp [s,inputStore]
  have h41 : s 41 = [] := by simp [s,inputStore]
  have h := fits_lt C hs
  rw [Select.run_one s xs a h0 h3 h4 h41 h ha, Select.run_one _ xs b (by simp [h0])
    (by simp [h3]) (by simp [h4]) (by simp [h41]) h hb, Select.run_one _ xs e (by simp [h0])
    (by simp [h3]) (by simp [h4]) (by simp [h41]) h he,saveTail,NumberKit.run_moveN (by decide)]
  simp [s,inputStore,Prog.encodeTuple_cons,List.append_assoc,List.take_of_length_le hx]

end Foundations.CSM
