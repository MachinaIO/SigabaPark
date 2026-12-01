import Definitions.Def_Foundations_SigmaReplaySelectedKernel

/-! Full challenge tapes split around a selected coordinate. A fixed-width
one-hot selector accompanies the frozen coins so even zero-bit challenge
words distinguish the sessions. -/
namespace Foundations.SigmaReplayTapeLayout
open SigabaNeo SigmaReplayClosedSplice SigmaReplaySelectedKernel
def blocks {h B : ℕ} (t : Fin B → Chal h) := List.ofFn fun i => List.ofFn (t i)
def full {h B : ℕ} (t : Fin B → Chal h) := (blocks t).flatten
def pre {h B : ℕ} (t : Fin B → Chal h) (j : Fin B) := ((blocks t).take j).flatten
def post {h B : ℕ} (t : Fin B → Chal h) (j : Fin B) := ((blocks t).drop (j+1)).flatten
def selector {B : ℕ} (j : Fin B) := List.ofFn fun i : Fin B => decide (i=j)
theorem lengths {w : ℕ} (xs : List Word) (hw : ∀ x∈xs,x.length=w) : xs.flatten.length=xs.length*w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [ih (fun y hy => hw y (by simp [hy])),hw x (by simp),Nat.succ_mul,Nat.add_comm]
theorem width {B h : ℕ} (t : Fin B → Chal h) : (full t).length=B*h := by
  rw [full,lengths (w:=h) _ (by intro w hw;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw;exact List.length_ofFn),blocks,List.length_ofFn]
theorem updated {B h : ℕ} (t : Fin B → Chal h) (j : Fin B) (a : Chal h) :
    blocks (Function.update t j a)=(blocks t).set j (List.ofFn a) := by
  apply List.ext_getElem
  · simp [blocks]
  · intro k hl hr
    have bound : k<B := by simpa [blocks] using hl
    by_cases eq : (⟨k,bound⟩ : Fin B)=j
    · subst j;simp [blocks,List.getElem_set]
    · have ne : k≠j.val := fun e => eq (Fin.ext e)
      simp [blocks,List.getElem_set,Function.update_of_ne eq,ne,Ne.symm ne]
theorem replaced {B h : ℕ} (t : Fin B → Chal h) (j : Fin B) (a : Chal h) :
    pre t j++List.ofFn a++post t j=full (Function.update t j a) := by
  rw [full,updated,List.set_eq_take_append_cons_drop,if_pos (by simpa [blocks] using j.isLt)]
  simp [pre,post,List.append_assoc]
theorem split {B h : ℕ} (t : Fin B → Chal h) (j : Fin B) : pre t j++List.ofFn (t j)++post t j=full t := by
  simpa using replaced t j (t j)
theorem flat_inj {h : ℕ} (xs ys : List Word) (hx : ∀ x∈xs,x.length=h) (hy : ∀ y∈ys,y.length=h)
    (hl : xs.length=ys.length) (he : xs.flatten=ys.flatten) : xs=ys := by
  induction xs generalizing ys with
  | nil => simpa using hl.symm
  | cons a xs ih =>
    cases ys with
    | nil => simp at hl
    | cons b ys =>
      have ha := hx a (by simp)
      have hb := hy b (by simp)
      have eq := congrArg (List.take h) he
      simp only [List.flatten_cons,List.take_append_of_le_length ha.ge,List.take_append_of_le_length hb.ge,
        List.take_of_length_le ha.le,List.take_of_length_le hb.le] at eq
      subst b
      exact congrArg (a::·) (ih ys (fun w hw => hx w (by simp [hw])) (fun w hw => hy w (by simp [hw]))
        (by simpa using hl) (List.append_cancel_left he))
theorem injective {B h : ℕ} : Function.Injective (@full h B) := by
  intro a b e
  have eq := flat_inj (h:=h) (blocks a) (blocks b)
    (by intro w hw;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw;exact List.length_ofFn)
    (by intro w hw;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw;exact List.length_ofFn) (by simp [blocks]) e
  funext i;exact List.ofFn_injective (congrFun (List.ofFn_injective eq) i)
theorem selector_inj {B : ℕ} : Function.Injective (@selector B) := by
  intro a b eq
  have := congrFun (List.ofFn_injective eq) a
  simpa using this
def layout (x : Config) (coins : Word) (g : x.g=x.B+coins.length) (n : x.n=x.B*x.h)
    (jlen : x.j=2*(x.g+x.n)+4) (cap : x.g≤x.cap ∧ x.n≤x.cap ∧ x.h≤x.cap) : Layout x where
  coins i := selector i++coins
  full := @full x.h x.B
  pre := @pre x.h x.B
  post := @post x.h x.B
  coinsLen i := by simp [selector,g]
  fullLen t := (width t).trans n.symm
  old := @split x.B x.h
  fresh := @replaced x.B x.h
  cap := cap
  jobLen t j := by
    have eq := congrArg List.length (split t j)
    simp only [List.length_append,List.length_ofFn,width] at eq
    simp [job,GGM.length_encodeTuple',selector,jlen,g,n];omega
  injective := by
    intro ⟨a,i⟩ ⟨b,j⟩ eq
    change job (selector i++coins) (pre a i) (List.ofFn (a i)) (post a i)=job (selector j++coins) (pre b j) (List.ofFn (b j)) (post b j) at eq
    unfold job at eq
    have e := encodeTuple_injective eq
    simp only [List.cons.injEq,List.append_cancel_right_eq, and_true] at e
    obtain ⟨sel,pr,ch,po⟩ := e
    have ij := selector_inj sel
    subst j
    have same := split a i
    rw [pr,ch,po,split] at same
    exact Prod.ext (injective same.symm) rfl
end Foundations.SigmaReplayTapeLayout
