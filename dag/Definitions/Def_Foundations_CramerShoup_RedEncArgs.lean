import Definitions.Def_Foundations_CramerShoup_RedAccess

/-! # Supplying the packed key and message to the local AE call -/
namespace Foundations.CSM.EncArgs
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode FieldPath QueryState
open SelectCall (scan_single)
variable (C : CramerShoup.Comp)

def code (nested : Bool) : List Instr :=
  [fieldAt 3 0 0,fieldAt 4 0 1,fieldAt 5 4 2,.get 6 4 (dropFields 3),
   if nested then fieldAt 7 6 0 else copy 7 6,
   if nested then fieldAt 8 6 2 else fieldAt 8 7 0,
   fieldAt 9 7 3,fieldAt 10 7 4,fieldAt 11 7 5,.tuple 12 [9,10,11],.put 15 [],
   .select 16 3 15 15 12,.select 16 5 15 16 15,fieldAt 17 3 0,.put 18 (pwC C),
   .tuple 19 [18,8,17],.tuple 1 [19,16,4]]

def mark (s : Data) (m : Option Word) := if s.replay = [] ∧ m.isSome then QueryState.pre s else []
def encoded (m : Option Word) := (m.map MultiTapeTM.frame).getD []
def arg (s : Data) (m : Option Word) := encodeTuple [pwC C,s.key,m.getD []]
def output (nested : Bool) (s : Data) (m : Option Word) :=
  encodeTuple [arg C s m,mark s m,packet nested s]

theorem bounded (b : Bool) : Bounded (fun C _ => machine C (code C b)) := by
  apply boundedCode _ 5000
  intro C; cases b <;> simp only [code,Bool.false_eq_true,ite_true,ite_false] <;> packet_weight

def root (n : ℕ) (b : Bool) (raw : Word) := if b then Access.get n 0 raw else raw
def keyAt (n : ℕ) (b : Bool) (raw : Word) :=
  if b then Access.get n 2 raw else Access.get n 0 (root n b raw)

def header (n : ℕ) (r : Word) := Access.pack n [Access.get n 3 r,Access.get n 4 r,Access.get n 5 r]

def result (n : ℕ) (b : Bool) (pw x : Word) :=
  let m := Access.get n 0 x
  let st := Access.get n 1 x
  let raw := follow n (dropFields 3) st
  let hdr := header n (root n b raw)
  let marker := if Access.get n 2 st = [] then (if m = [] then [] else hdr) else []
  Access.pack n [Access.pack n [pw.take n,keyAt n b raw,Access.get n 0 m],marker,st]

private theorem execute (b : Bool) (x : Word) :
    eval (nn C) (code C b) (inputStore 0 x) 1 = result (nn C) b (pwC C) x := by cases b <;> rfl

theorem root_eq (b : Bool) (s : Data) (hs : QueryState.Fits C s) :
    root (nn C) b (seed b s) = QueryState.body b s := by
  have h := (Access.seed_size C b s hs).1
  cases b with
  | false => rfl
  | true =>
    exact Access.at_tuple [QueryState.body true s,s.line,s.key] 0 (by change 0 < 3; decide) (by change (seed true s).length ≤ nn C; unfold nn Nb; omega)

theorem key_eq (b : Bool) (s : Data) (hs : QueryState.Fits C s) :
    keyAt (nn C) b (seed b s) = s.key := by
  have hh := Access.seed_size C b s hs
  cases b with
  | false =>
    exact Access.at_tuple [s.key,s.pk,s.ctx,s.v,s.w,s.tag] 0 (by change 0 < 6; decide)
      (by change (QueryState.body false s).length ≤ nn C; unfold nn Nb; omega)
  | true =>
    exact Access.at_tuple [QueryState.body true s,s.line,s.key] 2 (by change 2 < 3; decide)
      (by change (seed true s).length ≤ nn C; unfold nn Nb; omega)

theorem header_eq (b : Bool) (s : Data) (hs : QueryState.Fits C s) :
    header (nn C) (QueryState.body b s) = QueryState.pre s := by
  let xs := [if b then s.arg else s.key,s.pk,s.ctx,s.v,s.w,s.tag]
  have h := (Access.seed_size C b s hs).2
  have hn : (encodeTuple xs).length ≤ nn C := by change (QueryState.body b s).length ≤ nn C; unfold nn Nb; omega
  change Access.pack _ [Access.get _ 3 (encodeTuple xs),Access.get _ 4 (encodeTuple xs),Access.get _ 5 (encodeTuple xs)] = _
  rw [Access.at_tuple xs 3 (by change 3 < 6; decide) hn,Access.at_tuple xs 4 (by change 4 < 6; decide) hn,Access.at_tuple xs 5 (by change 5 < 6; decide) hn]
  unfold QueryState.Fits mass at hs
  apply Access.pack_eq
  intro x hx; simp [xs] at hx; rcases hx with rfl|rfl|rfl <;> unfold nn Nb <;> omega

theorem read_message (m : Option Word) (hm : (m.getD []).length ≤ Sz C) :
    Access.get (nn C) 0 (encoded m) = m.getD [] := by
  have hp : 1 ≤ Sz C := by unfold Sz; omega
  cases m with
  | none => simp [encoded,Access.get,field,follow,scan_nil]
  | some a =>
    simp only [Option.getD_some] at hm
    simp [encoded,Access.get,field,follow,scan_single _ _ (show a.length < nn C by unfold nn Nb; omega)]

theorem run (b : Bool) (s : Data) (m : Option Word) (hs : QueryState.Fits C s)
    (hm : (m.getD []).length ≤ Sz C) :
    (machine C (code C b)).run (encodeTuple [encoded m,packet b s]) = PMF.pure (output C b s m) := by
  have hsz := QueryState.size C b s hs
  have hpos : 1 ≤ Sz C := by unfold Sz; omega
  have hpw : (pwC C).length ≤ Sz C := by unfold Sz; omega
  have hcap : (packet b s).length ≤ nn C := by unfold nn Nb; omega
  have hi : (encodeTuple [encoded m,packet b s]).length ≤ nn C := by
    cases m <;> simp [encoded,encodeTuple_cons,encodeTuple_nil,nn,Nb] at * <;> omega
  rw [PacketCode.run _ _ _ (by omega),execute]
  unfold result
  rw [Access.at_tuple _ 0 (by change 0 < 2; decide) hi,Access.at_tuple _ 1 (by change 1 < 2; decide) hi]
  dsimp only [List.getElem_cons_zero,List.getElem_cons_succ]
  rw [Access.rest _ b s hcap,Access.private_field b s 2 (by decide) hcap,root_eq C b s hs,key_eq C b s hs,header_eq C b s hs,read_message C m hm]
  simp only [List.getElem_cons_zero,List.getElem_cons_succ,List.take_of_length_le (show (pwC C).length ≤ nn C by unfold nn Nb; omega)]
  unfold QueryState.Fits mass at hs
  have hargs : Access.pack (nn C) [pwC C,s.key,m.getD []] = arg C s m := by
    apply Access.pack_eq; intro x hx
    simp at hx; rcases hx with rfl|rfl|rfl <;> unfold nn Nb <;> omega
  rw [hargs]
  have hg : (if s.replay = [] then (if encoded m = [] then [] else QueryState.pre s) else []) = mark s m := by
    cases m <;> by_cases hr : s.replay = [] <;> simp [encoded,mark,hr,ElGamalE.frame_ne_nil]
  rw [hg]
  congr 1
  apply Access.pack_eq
  intro x hx; simp at hx
  rcases hx with rfl|rfl|rfl
  · simp [arg,encodeTuple_cons,encodeTuple_nil,nn,Nb]; omega
  · unfold mark; split <;> simp [QueryState.pre,encodeTuple_cons,encodeTuple_nil,nn,Nb] <;> omega
  · exact hcap

end Foundations.CSM.EncArgs
