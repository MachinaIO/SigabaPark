import Definitions.Def_Foundations_CramerShoup_RedForwardEnc
import Definitions.Def_Foundations_CramerShoup_RedDecGate

/-! # Prefix matching inside an adaptive decryption request -/
namespace Foundations.CSM.DecProbe
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode FieldPath QueryState
variable (C : CramerShoup.Comp)

def code (b : Bool) : List Instr :=
  [fieldAt 3 0 0,fieldAt 4 0 1,.get 5 3 (dropFields 3),if b then fieldAt 6 5 0 else copy 6 5,
   fieldAt 7 6 3,fieldAt 8 6 4,fieldAt 9 6 5,.tuple 10 [7,8,9,4],.tuple 1 [10,0]]

def evalWord (n : ℕ) (b : Bool) (x : Word) :=
  let r := EncArgs.root n b (follow n (dropFields 3) (Access.get n 0 x))
  Access.pack n [Access.pack n [Access.get n 3 r,Access.get n 4 r,Access.get n 5 r,Access.get n 1 x],x]

theorem execute (b : Bool) (n : ℕ) (x : Word) :
    eval n (code b) (inputStore 0 x) 1 = evalWord n b x := by cases b <;> rfl

def request (s : Data) (q : Word) := encodeTuple [s.v,s.w,s.tag,q]

theorem prep (b : Bool) (s : Data) (q : Word) (hs : QueryState.Fits C s) (hq : q.length < Nb C) :
    let x := encodeTuple [packet b s,q]
    (machine C (code b)).run x = PMF.pure (encodeTuple [request s q,x]) := by
  intro x
  have hp : 1 ≤ Sz C := by unfold Sz; omega
  have hb := QueryState.size C b s hs
  have hn : (packet b s).length ≤ nn C := by unfold nn Nb; omega
  have hx : x.length ≤ nn C := by simp [x,encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  rw [PacketCode.run _ _ _ (by omega),execute]
  unfold evalWord
  rw [Access.at_tuple [packet b s,q] 0 (by change 0 < 2; decide) hx,Access.at_tuple [packet b s,q] 1 (by change 1 < 2; decide) hx]
  dsimp only [List.getElem_cons_zero,List.getElem_cons_succ]
  rw [Access.rest _ b s hn,EncArgs.root_eq C b s hs]
  let fs := [if b then s.arg else s.key,s.pk,s.ctx,s.v,s.w,s.tag]
  have hlen : (encodeTuple fs).length ≤ nn C := by
    have h := (Access.seed_size C b s hs).2; change (encodeTuple fs).length ≤ 600*Sz C at h; unfold nn Nb; omega
  change PMF.pure (Access.pack _ [Access.pack _ [Access.get _ 3 (encodeTuple fs), Access.get _ 4 (encodeTuple fs),
    Access.get _ 5 (encodeTuple fs),q],x]) = _
  rw [Access.at_tuple fs 3 (by change 3 < 6; decide) hlen,Access.at_tuple fs 4 (by change 4 < 6; decide) hlen,
    Access.at_tuple fs 5 (by change 5 < 6; decide) hlen]
  change PMF.pure (Access.pack _ [Access.pack _ [s.v,s.w,s.tag,q],x]) = _
  unfold QueryState.Fits mass at hs
  rw [Access.pack_eq (xs := [s.v,s.w,s.tag,q]) (by intro y hy; simp at hy; rcases hy with rfl|rfl|rfl|rfl <;> unfold nn Nb at * <;> omega)]
  congr 1; apply Access.pack_eq; intro y hy; simp at hy; rcases hy with rfl|rfl
  · simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  · exact hx

noncomputable def probe (b : Bool) := (machine C (code b)).andThenLin
  (Carry.onFirst ((DecGate.route C).machine C) (nn C))

theorem bounded (b : Bool) : Bounded (fun C _ => probe C b) := by
  apply Bounded.seq _ (bounded_carry DecGate.bounded)
  apply boundedCode _ 4000; intro C; cases b <;> simp only [code,Bool.false_eq_true,ite_false,ite_true] <;> packet_weight

open Classical in
theorem run (b : Bool) (s : Data) (q : Word) (hs : QueryState.Fits C s) (hq : q.length < Nb C)
    (hv : s.v.length < Nb C) (hw : s.w.length < Nb C) (ht : s.tag.length < Nb C) :
    let x := encodeTuple [packet b s,q]
    (probe C b).run x = PMF.pure (encodeTuple [if DecGate.matchesPrefix C s.v s.w s.tag q
      then MultiTapeTM.frame (rawC C q) else [],x]) := by
  intro x
  have hp := QueryState.size C b s hs
  have h : (encodeTuple [request s q,x]).length ≤ nn C := by
    unfold QueryState.Fits mass at hs
    simp [request,x,encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; have : 1 ≤ Sz C := by unfold Sz; omega
    omega
  rw [probe,Machine.run_andThenLin,prep C b s q hs hq,PMF.pure_bind,encodeTuple_cons,
    Carry.run_onFirst _ _ _ _ (by simpa only [x,encodeTuple_cons] using h),request,DecGate.run C s.v s.w s.tag q hv hw ht hq]
  simp [x,encodeTuple_cons]

end Foundations.CSM.DecProbe
