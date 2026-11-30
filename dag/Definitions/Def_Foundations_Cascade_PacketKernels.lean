import Definitions.Def_Foundations_Cascade_PacketStart
import Definitions.Def_Foundations_Cascade_PacketRequest

/-! # Closed preparation and bounded resumption for cascade packets

Preparation executes both index samplers and extracts the host word. An
unexpected reply width is replaced by a full-width default before resumption.
For every legal host, this replacement preserves its forwarding law.
-/
namespace Foundations.Cascade.PacketKernels
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open NMAC LazySim LazyChildren NodeDispatch ForwardPacket PrivateState ReachablePacket ShamirRoot

def repair (k : ℕ) (a : Word) := if a.length=k then a else unary k
theorem repair_length (k : ℕ) (a : Word) : (repair k a).length=k := by
  by_cases h : a.length=k <;> simp [repair,h,unary]

theorem canonical (n : ℕ) (x tail : Word) (hx : x.length=n) :
    ChaumPedersen.Verify.payload n (MultiTapeTM.frame x ++ tail)=x := by
  let s := inputStore (0 : Fin 42) (MultiTapeTM.frame x++tail)
  have h := DHM.run_unframeN (o := (14 : Fin 42)) (x := 0) (by decide) x tail s (by simp [s,inputStore])
  rw [hx,ChaumPedersen.Verify.parse_raw (by decide)] at h
  simpa [s,inputStore] using congrFun h 14

theorem word_valid (n w : ℕ) (xs : List Word) (h : ∀ x∈xs,x.length=n) :
    PacketRequest.word n w (encodeTuple xs)=xs.getD w [] := by
  have hn (m : ℕ) : ChaumPedersen.Verify.payload m []=[] := by
    induction m <;> simp_all [ChaumPedersen.Verify.payload]
  induction w generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [PacketRequest.word,encodeTuple_nil,hn]
    | cons x xs => simpa [PacketRequest.word,encodeTuple_cons] using canonical n x (encodeTuple xs) (h x (by simp))
  | succ w ih =>
    cases xs with
    | nil => simp [PacketRequest.word,encodeTuple_nil,hn]
    | cons x xs =>
      have hl : (MultiTapeTM.frame x).length=PacketRequest.stride n := by simp [PacketRequest.stride,h x (by simp)]
      rw [PacketRequest.word,encodeTuple_cons,Nat.succ_mul,Nat.add_comm,← hl,← List.drop_drop,List.drop_left,hl]
      exact ih xs (fun y hy => h y (by simp [hy]))

noncomputable def prep (ell t1 t2 n T : ℕ) (q : Word) (st : Private) :=
  (start (indices ell t1 t2) ([],[]) st).map fun ctx =>
    (PacketRequest.word n ctx.1.1 q,ContextTape.code T ctx)

noncomputable def resume (s k n ell s' T : ℕ) (f : Impl PRF.sig) (q a mid : Word) :=
  localStep s k n ell s' T f q (repair k a) (ContextTape.read T mid)

theorem step (s k n ell s' t1 t2 T : ℕ) (f : Impl PRF.sig) (V : Word → Word)
    (hV : ∀ x : Word,x.length=n → (V x).length=k) (o : Fin 1) (q : Word) (st : Private) :
    (prep ell t1 t2 n T q st).bind (fun z => resume s k n ell s' T f q
      (ForwardReduction.hostAnswer n V z.1) z.2) = BoundedDispatch.oracle s k n ell s' t1 t2 T f V (o,q) st := by
  rw [prep,PMF.bind_map]
  unfold BoundedDispatch.oracle handler visit
  apply Probability.PMF.bind_congr_on_support
  intro ctx _
  simp only [Function.comp_apply,resume,ContextTape.read_code T ctx,localStep,PMF.map_comp]
  congr 1
  unfold BoundedDispatch.capped
  split
  · unfold pfW
    cases hd : decodeBy PrefixFreePRF.tupleEmb q with
    | none => rfl
    | some xs =>
      simp only
      split
      · rename_i ha
        cases hf : ctx.2.1.find? (fun e => decide (e.1=xs)) with
        | some e => rfl
        | none => rw [dispatch_congr s k n ell ctx.1.1 ctx.1.2 f _ V xs ctx.2.2 (by
            intro hx
            have hq : encodeTuple xs=q := by
              unfold decodeBy at hd
              split at hd
              · rename_i e
                cases hd
                exact Classical.choose_spec e
              · contradiction
            rw [← hq,word_valid n ctx.1.1 xs ha.2.1.2,ForwardReduction.hostAnswer,if_pos hx,
              repair,if_pos (hV _ hx)])]
      · rfl
  · rfl

theorem support (s k n ell s' t1 t2 T : ℕ) (q : Word) (st : Private)
    (hg : Inv (cp (prfP s k n) ell s') T (2^t2) st) (z : Word × Word)
    (hz : z∈(prep ell t1 t2 n T q st).support) :
    ∃ ctx, Good (cp (prfP s k n) ell s') T (2^t2) ctx ∧
      z=(PacketRequest.word n ctx.1.1 q,ContextTape.code T ctx) := by
  obtain ⟨ctx,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  exact ⟨ctx,start_good hg _ hc,rfl⟩

theorem preserve (s k n ell s' t1 t2 T : ℕ) (f : Impl PRF.sig) (F : Word → Word → Word)
    (hc : Computes (prfP s k n) f F) (hw : PRF.WellFormed (prfP s k n) f) (q : Word) (st : Private)
    (hg : Inv (cp (prfP s k n) ell s') T (2^t2) st) (z : Word × Word)
    (hz : z∈(prep ell t1 t2 n T q st).support) (a : Word) (r : Word × Private)
    (hr : r∈(resume s k n ell s' T f q a z.2).support) :
    Inv (cp (prfP s k n) ell s') T (2^t2) r.2 ∧ r.1.length≤k := by
  obtain ⟨ctx,hs,rfl⟩ := support _ _ _ _ _ _ _ _ _ _ hg _ hz
  simp only [resume,ContextTape.read_code T ctx] at hr
  exact local_good _ _ _ _ _ _ _ f F hc hw _ _ (repair_length ..) _ hs _ hr

def capacity (p : PrefixFreePRF.Params) (T I : ℕ) :=
  2*T+2*ContextTape.bound p T I+2*p.blockLen+p.outLen+4

noncomputable def stage (p : PrefixFreePRF.Params) (T t1 t2 : ℕ) : Stage :=
  let N := capacity p T (2^t2)
  seq (PacketStart.stage N T p.maxBlocks t1 t2)
    ⟨PacketRequest.machine p.blockLen p.outLen p.maxBlocks N,_,PacketRequest.cost_machine ..⟩

theorem prepared (p : PrefixFreePRF.Params) (T t1 t2 : ℕ) (q : Word) (st : Private)
    (hq : q.length≤T) (hg : Inv p T (2^t2) st) :
    (stage p T t1 t2).M.run (encodeTuple [q,ContextTape.persistent T st]) =
      (prep p.maxBlocks t1 t2 p.blockLen T q st).map (fun z => encodeTuple [ComparePhase.request z.1 p.outLen,z.2]) := by
  have hi := length_inv hg
  rw [stage,ShamirRoot.seq,Machine.run_andThenLin,PacketStart.stage_run _ _ _ _ _ _ _ (by
    rw [PRFMAC.length_two];unfold capacity;omega),PMF.bind_map,prep,PMF.map_comp,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro ctx hctx
  have h := start_good hg ctx hctx
  have hl := length_good h
  exact PacketRequest.run_machine _ _ _ _ _ q ctx h.1 (by unfold capacity;omega) (by
    rw [PRFMAC.length_two];unfold capacity;omega)

end Foundations.Cascade.PacketKernels
