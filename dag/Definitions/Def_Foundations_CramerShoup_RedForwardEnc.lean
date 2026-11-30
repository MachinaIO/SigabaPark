import Definitions.Def_Foundations_CramerShoup_RedEncRoutine

/-! # Preparing an external symmetric challenge and saving its continuation -/
namespace Foundations.CSM.ForwardEnc
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode QueryState
variable (C : CramerShoup.Comp)

def duplicate : List Instr := [fieldAt 3 0 1,.tuple 1 [0,3]]
def emit : List Instr := [fieldAt 3 0 0,fieldAt 4 0 1,fieldAt 5 3 1,fieldAt 6 3 2,
  .tuple 7 [5,6],.tuple 1 [4,7]]

theorem run_dup (st q : Word) (h : (encodeTuple [st,q]).length ≤ nn C) (hq : q.length ≤ nn C) :
    (machine C duplicate).run (encodeTuple [st,q]) = PMF.pure (encodeTuple [encodeTuple [st,q],q]) := by
  rw [PacketCode.run _ _ _ (by omega)]
  change PMF.pure (Access.pack _ [encodeTuple [st,q],Access.get _ 1 (encodeTuple [st,q])]) = _
  rw [Access.at_tuple _ 1 (by change 1 < 2; decide) h]
  congr 1
  apply Access.pack_eq; intro y hy; simp at hy; rcases hy with rfl|rfl <;> assumption

def output (q p st : Word) := encodeTuple [q,encodeTuple [p,st]]

theorem run_emit (a p st q : Word) (hu0 : (encodeTuple [a,p,st]).length < nn C) (hq : q.length < nn C) :
    (machine C emit).run (encodeTuple [encodeTuple [a,p,st],q]) = PMF.pure (output q p st) := by
  let u := encodeTuple [a,p,st]
  let x := encodeTuple [u,q]
  change (machine C emit).run x = _
  rw [PacketCode.run _ _ _ (by simp [x,encodeTuple_cons,encodeTuple_nil]; change u.length < nn C at hu0; omega)]
  change PMF.pure (Access.pack _ [Access.get _ 1 x,Access.pack _ [Access.get _ 1 (Access.get _ 0 x),
    Access.get _ 2 (Access.get _ 0 x)]]) = _
  have hu : u.length ≤ nn C := hu0.le
  have h0 : Access.get (nn C) 0 x = u := by
    simp [Access.get,x,FieldPath.field,FieldPath.follow,encodeTuple_cons,scan_frame,(show u.length < nn C from hu0)]
  have h1 : Access.get (nn C) 1 x = q := by
    simp [Access.get,x,FieldPath.field,FieldPath.follow,encodeTuple_cons,encodeTuple_nil,scan_frame,SelectCall.scan_single,hq,(show u.length < nn C from hu0)]
  rw [h0,h1]
  change PMF.pure (Access.pack _ [q,Access.pack _ [Access.get _ 1 u,Access.get _ 2 u]]) = _
  rw [Access.at_tuple [a,p,st] 1 (by change 1 < 3; decide) hu,Access.at_tuple [a,p,st] 2 (by change 2 < 3; decide) hu]
  change PMF.pure (Access.pack _ [q,Access.pack _ [p,st]]) = _
  simp only [u,encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil] at hu
  rw [Access.pack_eq (xs := [p,st]) (by intro y hy; simp at hy; rcases hy with rfl|rfl <;> omega)]
  congr 1; apply Access.pack_eq; intro y hy; simp at hy; rcases hy with rfl|rfl
  · exact hq.le
  · simp [encodeTuple_cons,encodeTuple_nil]; omega

noncomputable def select (nested : Bool) :=
  (SelectCall.choose C false).andThenLin (machine C (EncArgs.code C nested))
noncomputable def prepare (nested : Bool) := (machine C duplicate).andThenLin
  ((Carry.onFirst (select C nested) (nn C)).andThenLin (machine C emit))

theorem bounded (nested : Bool) : Bounded (fun C _ => prepare C nested) := by
  have hd : Bounded (fun C _ => machine C duplicate) := by
    apply boundedCode _ 500; intro C; unfold duplicate; packet_weight
  have he : Bounded (fun C _ => machine C emit) := by
    apply boundedCode _ 1000; intro C; unfold emit; packet_weight
  exact Bounded.seq hd (Bounded.seq (bounded_carry (Bounded.seq (SelectCall.bounded_choose false) (EncArgs.bounded nested))) he)

theorem run (nested : Bool) (s : Data) (q : Word) (hs : QueryState.Fits C s) (hq : q.length < Nb C)
    (hdom : C.pC.msgLens = C.p.msgLens) :
    (prepare C nested).run (encodeTuple [packet nested s,q]) =
      PMF.pure (output q (EncArgs.mark s (CPACipher.lorPair C.pC false q)) (packet nested s)) := by
  let m := CPACipher.lorPair C.pC false q
  let st := packet nested s
  let x := encodeTuple [st,q]
  have hst := QueryState.size C nested s hs
  change st.length ≤ 600*Sz C at hst
  have hp : 1 ≤ Sz C := by unfold Sz; omega
  have hm := LocalEncrypt.message_len C hdom false q
  change (m.getD []).length ≤ Sz C at hm
  have hw : (pwC C).length ≤ Sz C := by unfold Sz; omega
  have hk : s.key.length ≤ 128*Sz C := by unfold QueryState.Fits mass at hs; omega
  have hmark := LocalEncrypt.mark_bound C s m hs
  have h1 : st.length < nn C := by unfold nn Nb at *; omega
  have h2 : (encodeTuple [MultiTapeTM.frame q,st]).length ≤ nn C := by simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have h3 : x.length ≤ nn C := by simp [x,encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have h4 : (encodeTuple [x,q]).length ≤ nn C := by simp [x,encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have h5 : (EncArgs.output C nested s m).length < nn C := by
    change (encodeTuple [encodeTuple [pwC C,s.key,m.getD []],EncArgs.mark s m,st]).length < nn C
    simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have hselect : (select C nested).run x = PMF.pure (EncArgs.output C nested s m) := by
    rw [select,Machine.run_andThenLin,SelectCall.run_choose C false st q h1 hq h2,
      LocalEncrypt.selection C hdom,PMF.pure_bind,EncArgs.run C nested s m hs hm]
  rw [prepare,Machine.run_andThenLin,run_dup C st q h3 (by unfold nn; omega),PMF.pure_bind,Machine.run_andThenLin]
  rw [encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simpa only [x,encodeTuple_cons] using h4),hselect,PMF.pure_map,PMF.pure_bind]
  exact run_emit C _ _ _ _ h5 (by unfold nn; omega)

end Foundations.CSM.ForwardEnc
