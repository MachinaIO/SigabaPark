import Definitions.Def_Foundations_CramerShoup_RedDecDispatch

/-! # Completing a local or externally forwarded decryption -/
namespace Foundations.CSM.DecFinish
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode QueryState FieldPath
variable (C : CramerShoup.Comp)

def finish (boxed : Bool) : List Instr :=
  [fieldAt 3 0 0,fieldAt 4 0 1,fieldAt 5 0 2,fieldAt 6 0 3,if boxed then fieldAt 7 3 0 else copy 7 3,
   .put 8 [],.select 9 4 8 5 7,.tuple 1 [9,6]]

def value (n : ℕ) (boxed : Bool) (x : Word) :=
  let head := Access.get n 0 x
  let a := if boxed then Access.get n 0 head else head
  Access.pack n [if Access.get n 1 x = [] then Access.get n 2 x else a,Access.get n 3 x]

theorem finish_exec (n : ℕ) (b : Bool) (x : Word) : eval n (finish b) (inputStore 0 x) 1 = value n b x := by
  cases b <;> cases n <;> rfl

def box (b : Bool) (a : Word) := if b then encodeTuple [a] else a

theorem finish_run (b : Bool) (a tag f st : Word) (h : (encodeTuple [box b a,tag,f,st]).length ≤ nn C) :
    (machine C (finish b)).run (encodeTuple [box b a,tag,f,st]) =
      PMF.pure (encodeTuple [if tag = [] then f else a,st]) := by
  let xs := [box b a,tag,f,st]
  have h' : (encodeTuple xs).length ≤ nn C := h
  have hm := fun y hy => (Access.member_length xs y hy).le.trans h'
  rw [PacketCode.run _ _ _ (by omega),finish_exec]; dsimp only [value]
  rw [Access.at_tuple xs 0 (by change 0 < 4; decide) h',Access.at_tuple xs 1 (by change 1 < 4; decide) h',
    Access.at_tuple xs 2 (by change 2 < 4; decide) h',Access.at_tuple xs 3 (by change 3 < 4; decide) h']
  have hb : (if b then Access.get (nn C) 0 (box b a) else box b a) = a := by
    cases b with
    | false => rfl
    | true => exact Access.at_tuple [a] 0 (by change 0 < 1; decide) (hm _ (by simp [xs,box]))
  change PMF.pure (Access.pack _ [if tag = [] then f else (if b then Access.get _ 0 (box b a) else box b a),st]) = _
  rw [hb]
  have ha : a.length ≤ nn C := by
    have hh := hm (box b a) (by simp [xs])
    cases b <;> simp [box,encodeTuple_cons,encodeTuple_nil] at hh <;> omega
  congr 1; apply Access.pack_eq; intro y hy; simp at hy; rcases hy with rfl|rfl
  · split
    · apply hm; simp [xs]
    · exact ha
  · apply hm; simp [xs]

def external : List Instr := [fieldAt 3 0 0,.get 4 0 (dropFields 1),.tuple 1 [3,4]]

theorem external_run (req tag f st : Word) (h : (encodeTuple [req,tag,f,st]).length ≤ nn C) :
    (machine C external).run (encodeTuple [req,tag,f,st]) =
      PMF.pure (encodeTuple [req,encodeTuple [tag,f,st]]) := by
  let xs := [req,tag,f,st]
  have hr := Access.member_length xs req (by simp [xs])
  have hq : req.length < nn C := hr.trans_le h
  rw [PacketCode.run _ _ _ (by omega)]
  change PMF.pure (Access.pack _ [Access.get _ 0 (encodeTuple xs),follow _ (dropFields 1) (encodeTuple xs)]) = _
  rw [Access.at_tuple xs 0 (by change 0 < 4; decide) h]
  have hh : follow (nn C) (dropFields 1) (encodeTuple xs) = encodeTuple [tag,f,st] := by
    change follow _ [.tail] (MultiTapeTM.frame req ++ encodeTuple [tag,f,st]) = _
    rw [tail_frame _ _ _ hq]; rfl
  rw [hh]
  congr 1; apply Access.pack_eq; intro y hy; simp at hy; rcases hy with rfl|rfl
  · exact hq.le
  · simp only [encodeTuple_cons,List.length_append] at h ⊢; omega

def localArgs (b : Bool) : List Instr :=
  [fieldAt 3 0 0,fieldAt 4 0 1,fieldAt 5 0 2,fieldAt 6 0 3,.get 7 6 (dropFields 3),
   if b then fieldAt 8 7 2 else fieldAt 8 7 0,.put 9 [true],.tuple 10 [8,3,9],.tuple 1 [10,4,5,6]]

def localValue (n : ℕ) (b : Bool) (x : Word) :=
  let st := Access.get n 3 x
  let raw := follow n (dropFields 3) st
  Access.pack n [Access.pack n [EncArgs.keyAt n b raw,Access.get n 0 x,[true].take n],Access.get n 1 x,Access.get n 2 x,st]

theorem local_exec (b : Bool) (x : Word) :
    eval (nn C) (localArgs b) (inputStore 0 x) 1 = localValue (nn C) b x := by
  cases b <;> rfl

theorem local_run (b : Bool) (s : Data) (req tag f : Word) (hs : QueryState.Fits C s)
    (h : (encodeTuple [req,tag,f,packet b s]).length ≤ nn C)
    (ha : (encodeTuple [s.key,req,[true]]).length ≤ nn C) :
    let st := packet b s
    (machine C (localArgs b)).run (encodeTuple [req,tag,f,st]) =
      PMF.pure (encodeTuple [encodeTuple [s.key,req,[true]],tag,f,st]) := by
  intro st
  let xs := [req,tag,f,st]
  have hh : (encodeTuple xs).length ≤ nn C := h
  have hm := fun y hy => (Access.member_length xs y hy).le.trans hh
  rw [PacketCode.run _ _ _ (by change (encodeTuple xs).length ≤ 4*nn C+4; omega),local_exec]
  dsimp only [localValue]
  rw [Access.at_tuple xs 0 (by change 0 < 4; decide) hh,Access.at_tuple xs 1 (by change 1 < 4; decide) hh,
    Access.at_tuple xs 2 (by change 2 < 4; decide) hh,Access.at_tuple xs 3 (by change 3 < 4; decide) hh]
  dsimp only [xs,List.getElem_cons_zero,List.getElem_cons_succ]
  rw [List.take_of_length_le (show [true].length ≤ nn C by simp [nn,Nb,Sz]; omega),Access.rest _ b s (hm st (by simp [xs])),EncArgs.key_eq C b s hs,
    Access.pack_eq (xs := [s.key,req,[true]]) (fun y hy => (Access.member_length _ y hy).le.trans ha)]
  congr 1; apply Access.pack_eq; intro y hy; simp at hy; rcases hy with rfl|rfl|rfl|rfl
  · exact ha
  all_goals apply hm; simp [xs]

theorem bounded_finish (b : Bool) : Bounded (fun C _ => machine C (finish b)) := by
  apply boundedCode _ 1000; intro C; cases b <;> simp only [finish,Bool.false_eq_true,ite_true,ite_false] <;> packet_budget
theorem bounded_external : Bounded (fun C _ => machine C external) := by
  apply boundedCode _ 1000; intro C; unfold external; packet_budget
theorem bounded_local (b : Bool) : Bounded (fun C _ => machine C (localArgs b)) := by
  apply boundedCode _ 1000; intro C; cases b <;> simp only [localArgs,Bool.false_eq_true,ite_true,ite_false] <;> packet_budget

end Foundations.CSM.DecFinish
