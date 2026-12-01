import Definitions.Def_Foundations_CMACNormalizedGame

/-! A symbolic address remembers whether the first block absorbed the zero query
and whether the last block carries the full or padded mask. Distinct raw
messages, including the separate seed request, have prefix-incomparable
symbolic addresses. -/
namespace Foundations.CMACSymbolicPrefix
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion
structure Cell (n : ℕ) where
  value : Block n
  seed : Bool
  finalClass : Option Bool
  deriving DecidableEq

def plain {n} (x : Block n) : Cell n := ⟨x,false,none⟩
def last {n} (b : Bool) (x : Block n) : Cell n := ⟨x,false,some b⟩
def mark {n} (x : Cell n) : Cell n := {x with seed:=true}
def tailCode {n} (b : Bool) (xs : List (Block n)) (x : Block n) :=
  xs.map plain ++ [last b x]
def flagFirst {n} : List (Cell n) → List (Cell n)
  | [] => []
  | c::cs => mark c :: cs
def code {n} (m : DualFinalMask.Msg (Block n)) : List (Cell n) :=
  match m.2.1 with
  | [] => [last m.1 m.2.2]
  | a::xs => if a=0 then flagFirst (tailCode m.1 xs m.2.2)
    else plain a :: tailCode m.1 xs m.2.2

def values {n} (xs : List (Cell n)) :=
  (if xs.head?.any Cell.seed then [0] else []) ++ xs.map Cell.value

private theorem last_cons_append {α} (a x : α) (xs : List α) : (a::(xs++[x])).getLast?=some x := by
  exact List.getLast?_concat (l:=a::xs)

theorem decode {n} (m : DualFinalMask.Msg (Block n)) :
    values (code m)=m.2.1++[m.2.2] ∧ ((code m).getLast?.bind Cell.finalClass)=some m.1 := by
  rcases m with ⟨b,xs,x⟩
  cases xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs =>
    by_cases h : a=0
    · subst a;cases xs with
      | nil => simp [code,tailCode,flagFirst,values,mark,last]
      | cons c cs => simp [code,tailCode,flagFirst,values,mark,last,plain,List.map_map,Function.comp_def,last_cons_append]
    · simp [code,h,tailCode,values,plain,last,List.map_map,Function.comp_def,last_cons_append]

theorem inj {n} : Function.Injective (code (n:=n)) := by
  rintro ⟨b,xs,x⟩ ⟨c,ys,y⟩ eq
  have e := (decode (b,xs,x)).1.symm.trans ((congrArg values eq).trans (decode (c,ys,y)).1)
  have f := (decode (b,xs,x)).2.symm.trans ((congrArg (fun z => z.getLast?.bind Cell.finalClass) eq).trans (decode (c,ys,y)).2)
  change xs++[x]=ys++[y] at e
  obtain ⟨rfl,xy⟩ := List.append_inj (by exact e) (by have := congrArg List.length e;simp at this;omega)
  simp at xy f;subst y;subst c;rfl

theorem form {n} (m : DualFinalMask.Msg (Block n)) :
    ∃ xs y, code m=xs++[y] ∧ y.finalClass=some m.1 ∧ ∀ x∈xs,x.finalClass=none := by
  rcases m with ⟨b,xs,x⟩
  cases xs with
  | nil => exact ⟨[],last b x,rfl,rfl,by simp⟩
  | cons a xs =>
    by_cases h : a=0
    · subst a;cases xs with
      | nil => exact ⟨[],mark (last b x),by simp [code,flagFirst,tailCode],rfl,by simp⟩
      | cons c cs =>
        refine ⟨mark (plain c)::cs.map plain,last b x,by simp [code,flagFirst,tailCode],rfl,?_⟩
        simp [mark,plain]
    · refine ⟨plain a::xs.map plain,last b x,by simp [code,h,tailCode],rfl,?_⟩
      simp [plain]

theorem unique {n} (u v : DualFinalMask.Msg (Block n)) (h : (code u).IsPrefix (code v)) : u=v := by
  obtain ⟨xs,x,ex,fin,_⟩ := form u
  obtain ⟨ys,y,ey,_,interior⟩ := form v
  apply inj
  by_cases same : (code u).length=(code v).length
  · exact h.eq_of_length same
  have le := h.length_le
  rw [ex,ey] at h le same
  have lt : xs.length<ys.length := by simp at le same;omega
  have e := h.getElem (i:=xs.length) (by simp)
  simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero,List.getElem_append_left lt] at e
  have impossible := interior _ (List.getElem_mem lt)
  rw [←e,fin] at impossible
  contradiction

theorem seed_separate {n} (m : DualFinalMask.Msg (Block n)) :
    ¬ ([plain (0 : Block n)].IsPrefix (code m) ∨ (code m).IsPrefix [plain 0]) := by
  rcases m with ⟨b,xs,x⟩
  cases xs with
  | nil => simp [code,plain,last]
  | cons a xs =>
    by_cases h : a=0
    · subst a;cases xs <;> simp [code,flagFirst,tailCode,plain,last,mark]
    · simp [code,h,tailCode,plain,last,Ne.symm h]

end Foundations.CMACSymbolicPrefix
