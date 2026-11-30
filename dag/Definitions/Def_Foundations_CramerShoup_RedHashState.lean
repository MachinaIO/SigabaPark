import Definitions.Def_Foundations_CramerShoup_RedSecretCall
import Definitions.Def_Foundations_CramerShoup_RedPacketWeight

/-! # Recomputing the target digest from the packed reduction state -/
namespace Foundations.CSM.HashState
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode FieldPath QueryState PacketWeight
variable (C : CramerShoup.Comp)

def code (b : Bool) : List Instr :=
  [fieldAt 3 0 0,fieldAt 4 0 1,.get 5 3 (dropFields 3),if b then fieldAt 6 5 0 else copy 6 5,
   fieldAt 7 6 2,fieldAt 8 7 0,fieldAt 9 6 3,fieldAt 10 6 4,.tuple 11 [9,10],.put 12 (pwH C),
   .tuple 13 [12,8,11],.tuple 1 [13,8,11,4,3]]

def computed (n : ℕ) (b : Bool) (pw x : Word) :=
  let st := Access.get n 0 x
  let u := EncArgs.root n b (follow n (dropFields 3) st)
  let sk := Access.get n 0 (Access.get n 2 u)
  let target := Access.pack n [Access.get n 3 u,Access.get n 4 u]
  Access.pack n [Access.pack n [pw.take n,sk,target],sk,target,Access.get n 1 x,st]

theorem execute (b : Bool) (x : Word) :
    eval (nn C) (code C b) (inputStore 0 x) 1 = computed (nn C) b (pwH C) x := by cases b <;> rfl

def target (s : Data) := encodeTuple [s.v,s.w]
def input (s : Data) (k : Word) := encodeTuple [pwH C,k,target s]

theorem prep (b : Bool) (s : Data) (r : CramerShoup.Rest) (q : Word)
    (hc : s.ctx = redContext C r s.v s.w) (hs : QueryState.Fits C s) (hq : q.length < Nb C) :
    let st := packet b s
    (machine C (code C b)).run (encodeTuple [st,q]) = PMF.pure (encodeTuple [input C s r.s,r.s,target s,q,st]) := by
  intro st
  let x := encodeTuple [st,q]
  have hp : 1 ≤ Sz C := by unfold Sz; omega
  have hb := QueryState.size C b s hs
  change st.length ≤ 600*Sz C at hb
  have hn : st.length ≤ nn C := by unfold nn Nb; omega
  have hx : x.length ≤ nn C := by simp [x,encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  rw [PacketCode.run _ _ _ (by change x.length ≤ 4*nn C+4; omega),execute]
  unfold computed
  rw [Access.at_tuple [st,q] 0 (by change 0 < 2; decide) hx,Access.at_tuple [st,q] 1 (by change 1 < 2; decide) hx]
  dsimp only [List.getElem_cons_zero,List.getElem_cons_succ]
  rw [Access.rest _ b s hn,EncArgs.root_eq C b s hs]
  let fs := [if b then s.arg else s.key,s.pk,s.ctx,s.v,s.w,s.tag]
  have hlen : (encodeTuple fs).length ≤ nn C := by
    have h := (Access.seed_size C b s hs).2; change (encodeTuple fs).length ≤ 600*Sz C at h; unfold nn Nb; omega
  change PMF.pure (Access.pack _ [Access.pack _ [_,Access.get _ 0 (Access.get _ 2 (encodeTuple fs)),
      Access.pack _ [Access.get _ 3 (encodeTuple fs),Access.get _ 4 (encodeTuple fs)]],
      Access.get _ 0 (Access.get _ 2 (encodeTuple fs)),Access.pack _ [Access.get _ 3 (encodeTuple fs),Access.get _ 4 (encodeTuple fs)],q,st]) = _
  rw [Access.at_tuple fs 2 (by change 2 < 6; decide) hlen,Access.at_tuple fs 3 (by change 3 < 6; decide) hlen,
    Access.at_tuple fs 4 (by change 4 < 6; decide) hlen]
  unfold QueryState.Fits mass at hs
  have hctx : (redContext C r s.v s.w).length ≤ 128*Sz C := by rw [← hc]; omega
  have sk : r.s.length < nn C := by
    simp [redContext,CSM.st,encodeTuple_cons,encodeTuple_nil] at hctx; unfold nn Nb; omega
  have first : Access.get (nn C) 0 s.ctx = r.s := by
    rw [hc]; unfold redContext CSM.st; rw [encodeTuple_cons,List.append_assoc]; exact Access.at_zero _ _ _ sk
  change PMF.pure (Access.pack _ [Access.pack _ [(pwH C).take _,Access.get _ 0 s.ctx,Access.pack _ [s.v,s.w]],
    Access.get _ 0 s.ctx,Access.pack _ [s.v,s.w],q,st]) = _
  rw [first,List.take_of_length_le (show (pwH C).length ≤ nn C by unfold nn Nb Sz; omega)]
  rw [Access.pack_eq (xs := [s.v,s.w]) (by intro y hy; simp at hy; rcases hy with rfl|rfl <;> unfold nn Nb <;> omega)]
  have ht : (target s).length ≤ 258*Sz C := by simp [target,encodeTuple_cons,encodeTuple_nil]; omega
  have hk : r.s.length ≤ 128*Sz C := by simp [redContext,CSM.st,encodeTuple_cons,encodeTuple_nil] at hctx; omega
  have hw : (pwH C).length ≤ Sz C := by unfold Sz; omega
  have hi : (input C s r.s).length ≤ nn C := by simp [input,encodeTuple_cons,encodeTuple_nil,nn,Nb]; omega
  change PMF.pure (Access.pack _ [Access.pack _ [pwH C,r.s,target s],r.s,target s,q,st]) = _
  rw [Access.pack_eq (xs := [pwH C,r.s,target s]) (by intro y hy; simp at hy; rcases hy with rfl|rfl|rfl <;> unfold nn Nb <;> omega)]
  congr 1; apply Access.pack_eq
  change ∀ y ∈ [input C s r.s,r.s,target s,q,st], _
  intro y hy; simp at hy; rcases hy with rfl|rfl|rfl|rfl|rfl <;> unfold nn Nb at * <;> omega

noncomputable def call (b : Bool) := (machine C (code C b)).andThenLin (normCall C (C.hH.machine TCRHash.Alg.hash))

theorem bounded (b : Bool) : Bounded (fun C _ => call C b) := by
  apply Bounded.seq _ (bounded_normCall _ (fun C t => (component_costs C t).1))
  apply boundedCode _ 3000; intro C; cases b <;> simp only [code,Bool.false_eq_true,ite_false,ite_true] <;> packet_budget

theorem run (b : Bool) (s : Data) (r : CramerShoup.Rest) (q : Word)
    (hc : s.ctx = redContext C r s.v s.w) (hs : QueryState.Fits C s) (hq : q.length < Nb C)
    (hk : r.s.length = C.pH.keyLen) (hv : s.v.length = C.P.width) (hw : s.w.length = C.P.width) :
    let st := packet b s
    (call C b).run (encodeTuple [st,q]) =
      PMF.pure (encodeTuple [CramerShoup.dig C r.s (target s),r.s,target s,q,st]) := by
  intro st
  have hb := QueryState.size C b s hs
  change st.length ≤ 600*Sz C at hb
  have hI : (encodeTuple [input C s r.s,r.s,target s,q,st]).length ≤ nn C := by
    simp [input,target,encodeTuple_cons,encodeTuple_nil,hv,hw,hk,nn,Nb]; unfold Nb Sz at *; omega
  rw [call,Machine.run_andThenLin,prep C b s r q hc hs hq,PMF.pure_bind,
    run_normCall C _ _ _ hI (by change Th C ≤ Nb C; unfold Nb Sz; omega),input,target,hash_raw,PMF.pure_map]

end Foundations.CSM.HashState
