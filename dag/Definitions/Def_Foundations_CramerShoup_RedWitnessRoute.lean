import Definitions.Def_Foundations_CramerShoup_RedHashState

/-! # Routing the padded candidate, commitment digest and private witness -/
namespace Foundations.CSM.WitnessRoute
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode FieldPath QueryState PacketWeight
variable (C : CramerShoup.Comp)

def pad : List Instr :=
  [fieldAt 3 0 0,fieldAt 4 0 1,fieldAt 5 0 2,fieldAt 6 0 3,fieldAt 7 0 4,.tuple 1 [6,3,4,5,6,7]]

theorem pad_run (dig k target q st : Word) (h : (encodeTuple [dig,k,target,q,st]).length ≤ nn C) :
    (machine C pad).run (encodeTuple [dig,k,target,q,st]) = PMF.pure (encodeTuple [q,dig,k,target,q,st]) := by
  let x := encodeTuple [dig,k,target,q,st]
  rw [PacketCode.run _ _ _ (by omega)]
  change PMF.pure (Access.pack _ [Access.get _ 3 x,Access.get _ 0 x,Access.get _ 1 x,Access.get _ 2 x,Access.get _ 3 x,Access.get _ 4 x]) = _
  rw [Access.at_tuple [dig,k,target,q,st] 3 (by change 3 < 5; decide) h,Access.at_tuple [dig,k,target,q,st] 0 (by change 0 < 5; decide) h,Access.at_tuple [dig,k,target,q,st] 1 (by change 1 < 5; decide) h,Access.at_tuple [dig,k,target,q,st] 2 (by change 2 < 5; decide) h,Access.at_tuple [dig,k,target,q,st] 4 (by change 4 < 5; decide) h]
  congr 1; apply Access.pack_eq; intro y hy
  apply (Access.member_length [dig,k,target,q,st] y ?_).le.trans h
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using (show y ∈ [dig,k,target,q,st] by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy ⊢; tauto)

theorem bounded_pad : Bounded (fun C _ => machine C pad) := by
  apply boundedCode _ 1000; intro C; unfold pad; packet_budget

def swap : List Instr :=
  [fieldAt 3 0 0,fieldAt 4 0 1,.tuple 1 [4,3]]

theorem swap_run (a b : Word) (h : (encodeTuple [a,b]).length ≤ nn C) :
    (machine C swap).run (encodeTuple [a,b]) = PMF.pure (encodeTuple [b,a]) := by
  let x := encodeTuple [a,b]
  rw [PacketCode.run _ _ _ (by omega)]
  change PMF.pure (Access.pack _ [Access.get _ 1 x,Access.get _ 0 x]) = _
  rw [Access.at_tuple [a,b] 1 (by change 1 < 2; decide) h,Access.at_tuple [a,b] 0 (by change 0 < 2; decide) h]
  congr 1; apply Access.pack_eq; intro y hy
  apply (Access.member_length [a,b] y ?_).le.trans h
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using (show y ∈ [a,b] by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy ⊢; tauto)

theorem bounded_swap : Bounded (fun C _ => machine C swap) := by
  apply boundedCode _ 1000; intro C; unfold swap; packet_budget

def install : List Instr :=
  [fieldAt 3 0 0,fieldAt 4 0 1,fieldAt 5 0 2,.tuple 1 [4,3,5]]

theorem install_run (fresh q st : Word) (h : (encodeTuple [fresh,q,st]).length ≤ nn C) :
    (machine C install).run (encodeTuple [fresh,q,st]) = PMF.pure (encodeTuple [q,fresh,st]) := by
  let x := encodeTuple [fresh,q,st]
  rw [PacketCode.run _ _ _ (by omega)]
  change PMF.pure (Access.pack _ [Access.get _ 1 x,Access.get _ 0 x,Access.get _ 2 x]) = _
  rw [Access.at_tuple [fresh,q,st] 1 (by change 1 < 3; decide) h,Access.at_tuple [fresh,q,st] 0 (by change 0 < 3; decide) h,Access.at_tuple [fresh,q,st] 2 (by change 2 < 3; decide) h]
  congr 1; apply Access.pack_eq; intro y hy
  apply (Access.member_length [fresh,q,st] y ?_).le.trans h
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using (show y ∈ [fresh,q,st] by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy ⊢; tauto)

theorem bounded_install : Bounded (fun C _ => machine C install) := by
  apply boundedCode _ 1000; intro C; unfold install; packet_budget

def group : List Instr :=
  [fieldAt 3 0 0,fieldAt 4 0 1,fieldAt 5 0 2,fieldAt 6 0 3,fieldAt 7 0 4,fieldAt 8 0 5,
   fieldAt 9 8 0,.tuple 10 [5,6,4,3],.tuple 11 [10,9],.tuple 1 [11,7,8]]

def groupValue (n : ℕ) (x : Word) :=
  let atF := fun i => Access.get n i x
  let arg := Access.pack n [atF 2,atF 3,atF 1,atF 0]
  Access.pack n [Access.pack n [arg,Access.get n 0 (atF 5)],atF 4,atF 5]

theorem group_exec (n : ℕ) (x : Word) : eval n group (inputStore 0 x) 1 = groupValue n x := rfl

theorem group_run (b : Bool) (s : Data) (a d k t q : Word) (hs : QueryState.Fits C s)
    (hI : (encodeTuple [a,d,k,t,q,packet b s]).length ≤ nn C)
    (hA : (encodeTuple [encodeTuple [k,t,d,a],s.witness]).length ≤ nn C) :
    let st := packet b s
    (machine C group).run (encodeTuple [a,d,k,t,q,st]) =
      PMF.pure (encodeTuple [encodeTuple [encodeTuple [k,t,d,a],s.witness],q,st]) := by
  intro st
  let xs := [a,d,k,t,q,st]
  have h : (encodeTuple xs).length ≤ nn C := hI
  have hmem : ∀ y ∈ xs, y.length ≤ nn C := fun y hy => (Access.member_length xs y hy).le.trans h
  have hst : st.length ≤ nn C := hmem _ (by simp [xs])
  rw [PacketCode.run _ _ _ (by change (encodeTuple xs).length ≤ 4*nn C+4; omega),group_exec]; dsimp only [groupValue]
  rw [Access.at_tuple xs 0 (by change 0 < 6; decide) h,
      Access.at_tuple xs 1 (by change 1 < 6; decide) h,
      Access.at_tuple xs 2 (by change 2 < 6; decide) h,
      Access.at_tuple xs 3 (by change 3 < 6; decide) h,
      Access.at_tuple xs 4 (by change 4 < 6; decide) h,
      Access.at_tuple xs 5 (by change 5 < 6; decide) h]
  change PMF.pure (Access.pack _ [Access.pack _ [Access.pack _ [k,t,d,a],Access.get _ 0 st],q,st]) = _
  rw [Access.private_field b s 0 (by decide) hst]
  change PMF.pure (Access.pack _ [Access.pack _ [Access.pack _ [k,t,d,a],s.witness],q,st]) = _
  rw [Access.pack_eq (xs := [k,t,d,a]) (by intro y hy; apply hmem; simp [xs] at hy ⊢; tauto)]
  rw [Access.pack_eq (xs := [encodeTuple [k,t,d,a],s.witness]) (fun y hy => (Access.member_length _ y hy).le.trans hA)]
  congr 1; apply Access.pack_eq; intro y hy; simp at hy; rcases hy with rfl|rfl|rfl
  · exact hA
  · apply hmem; simp [xs]
  · exact hst

theorem bounded_group : Bounded (fun C _ => machine C group) := by
  apply boundedCode _ 1500; intro C; unfold group; packet_budget

end Foundations.CSM.WitnessRoute
