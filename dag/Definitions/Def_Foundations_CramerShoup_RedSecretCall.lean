import Definitions.Def_Foundations_CramerShoup_RedDecProbe

/-! # Running the PKE decryption algorithm with the stored secret key -/
namespace Foundations.CSM.SecretCall
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode FieldPath QueryState
variable (C : CramerShoup.Comp)

def fields (r : CramerShoup.Rest) :=
  [r.s,ex C r.σ,ex C r.τ,ex C r.σ₁,ex C r.τ₁,ex C r.σ₂,ex C r.τ₂]

def recover (n : ℕ) (ctx : Word) :=
  Access.pack n [Access.get n 0 ctx,Access.get n 1 ctx,Access.get n 2 ctx,Access.get n 3 ctx,Access.get n 4 ctx,Access.get n 5 ctx,Access.get n 6 ctx]

theorem key (r : CramerShoup.Rest) (v w : Word) (h : (redContext C r v w).length ≤ nn C) :
    recover (nn C) (redContext C r v w) = st C r := by
  let xs := fields C r ++ [v,w]
  have he : redContext C r v w = encodeTuple xs := by
    simp [redContext,st,xs,fields,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [he] at h ⊢
  unfold recover
  rw [Access.at_tuple xs 0 (by change 0 < 9; decide) h,
      Access.at_tuple xs 1 (by change 1 < 9; decide) h,
      Access.at_tuple xs 2 (by change 2 < 9; decide) h,
      Access.at_tuple xs 3 (by change 3 < 9; decide) h,
      Access.at_tuple xs 4 (by change 4 < 9; decide) h,
      Access.at_tuple xs 5 (by change 5 < 9; decide) h,
      Access.at_tuple xs 6 (by change 6 < 9; decide) h]
  change Access.pack (nn C) (fields C r) = _
  apply Access.pack_eq
  intro y hy
  exact (Access.member_length xs y (List.mem_append_left _ hy)).le.trans h

def code (nested : Bool) : List Instr :=
  [fieldAt 3 0 0,fieldAt 4 0 1,.get 5 3 (dropFields 3),if nested then fieldAt 6 5 0 else copy 6 5,
   fieldAt 7 6 2,fieldAt 8 7 0,fieldAt 9 7 1,fieldAt 10 7 2,fieldAt 11 7 3,fieldAt 12 7 4,fieldAt 13 7 5,fieldAt 14 7 6,.tuple 15 [8,9,10,11,12,13,14],
   .put 16 (pwE C),.tuple 17 [16,15,4],.tuple 1 [17,0]]

def evalWord (n : ℕ) (nested : Bool) (pw x : Word) :=
  let s := Access.get n 0 x
  let root := EncArgs.root n nested (follow n (dropFields 3) s)
  Access.pack n [Access.pack n [pw.take n,recover n (Access.get n 2 root),Access.get n 1 x],x]

theorem execute (b : Bool) (x : Word) :
    eval (nn C) (code C b) (inputStore 0 x) 1 = evalWord (nn C) b (pwE C) x := by cases b <;> rfl

theorem prep (b : Bool) (s : Data) (r : CramerShoup.Rest) (q : Word)
    (hc : s.ctx = redContext C r s.v s.w) (hs : QueryState.Fits C s) (hq : q.length < Nb C) :
    let x := encodeTuple [packet b s,q]
    (machine C (code C b)).run x = PMF.pure (encodeTuple [decInput C r q,x]) := by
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
  change PMF.pure (Access.pack _ [Access.pack _ [_,recover _ (Access.get _ 2 (encodeTuple fs)),q],x]) = _
  rw [Access.at_tuple fs 2 (by change 2 < 6; decide) hlen]
  change PMF.pure (Access.pack _ [Access.pack _ [(pwE C).take _,recover _ s.ctx,q],x]) = _
  have hctx : (redContext C r s.v s.w).length ≤ 128*Sz C := by rw [← hc]; unfold QueryState.Fits mass at hs; omega
  rw [hc,key C _ _ _ (by unfold nn Nb; omega)]
  have hsk : (st C r).length ≤ 128*Sz C := by simp only [redContext,List.length_append] at hctx; omega
  have hw : (pwE C).length ≤ Sz C := by unfold Sz; omega
  rw [List.take_of_length_le (show (pwE C).length ≤ nn C by unfold nn Nb; omega)]
  rw [Access.pack_eq (xs := [pwE C,st C r,q]) (by intro y hy; simp at hy; rcases hy with rfl|rfl|rfl <;> unfold nn Nb at * <;> omega)]
  congr 1; apply Access.pack_eq; intro y hy; simp at hy; rcases hy with rfl|rfl
  · simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  · exact hx

noncomputable def call (b : Bool) := (machine C (code C b)).andThenLin (Carry.onFirst (decryptM C) (nn C))

set_option maxHeartbeats 800000 in
theorem bounded (b : Bool) : Bounded (fun C _ => call C b) := by
  apply Bounded.seq _ (bounded_carry bounded_decryptM)
  apply boundedCode _ 5000; intro C; cases b <;> simp only [code,Bool.false_eq_true,ite_false,ite_true] <;> packet_weight

theorem run (b : Bool) (s : Data) (r : CramerShoup.Rest) (q : Word) (t : ℕ) (hv : C.P.Valid)
    (hr : r ∈ (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).support)
    (hc : s.ctx = redContext C r s.v s.w) (hs : QueryState.Fits C s) (hq : q.length < Nb C) :
    let x := encodeTuple [packet b s,q]
    (call C b).run x = (CramerShoup.csDec C r q).map fun z => encodeTuple [encodeTuple [z],x] := by
  intro x
  have hb := QueryState.size C b s hs
  have hsk : (st C r).length ≤ 128*Sz C := by
    have hctx : s.ctx.length ≤ 128*Sz C := by unfold QueryState.Fits mass at hs; omega
    rw [hc,redContext,List.length_append] at hctx; omega
  have hw : (pwE C).length ≤ Sz C := by unfold Sz; omega
  have hI : (encodeTuple [decInput C r q,x]).length ≤ nn C := by
    simp [x,decInput,encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; have : 1 ≤ Sz C := by unfold Sz; omega
    omega
  rw [call,Machine.run_andThenLin,prep C b s r q hc hs hq,PMF.pure_bind,encodeTuple_cons,
    Carry.run_onFirst _ _ _ _ (by simpa only [x,encodeTuple_cons] using hI),run_decryptM C hv t r hr]
  simp [x,PMF.map_comp,Function.comp_def,encodeTuple_cons]

end Foundations.CSM.SecretCall
