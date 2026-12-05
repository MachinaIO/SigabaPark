import Definitions.Def_Foundations_PKERandomization
import Definitions.Def_Foundations_RejectionCPACost

/-! The public-encryption experiments ignore the decryption implementation.
For the reduction we install an explicit rejecting decryption program and
embed a one-channel adversary in a two-channel machine. Its clock is unchanged. -/
namespace Foundations.PKE.PublicEmbedding
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MultiTapeMachine
abbrev W := List Bool
noncomputable def reject := GlueP.boundedM (.prim (.clear 41)) 0
noncomputable def dummy (I : Impl sig) : Impl sig where
  machine i := if i=Alg.dec then reject else I.machine i
  deterministic i hi := by
    split
    · exact GlueP.deterministic_boundedM (.prim (.clear 41)) rfl 0
    · exact I.deterministic i hi
theorem keys (p : Params) (I : Impl sig) : keyGen p (dummy I) = keyGen p I := rfl
theorem encrypt (p : Params) (I : Impl sig) (pk m : W) :
    enc p (dummy I) pk m = enc p I pk m := rfl
theorem reject_law (p : Params) (I : Impl sig) (sk c : W) :
    dec p (dummy I) sk c = PMF.pure [] := by
  rw [dec,Glue.out1_eq_map _ _ rfl]
  change (reject.run _).map _ = _
  rw [reject,GlueP.run_boundedM _ (by trivial) (by rfl),PMF.pure_map]
  simp [run_prim,Prim.apply,StreamCipher.dec1,StreamCipher.decodeTuple_one_nil]

def extend (A : Machine 1) : Machine 2 where
  states := A.states
  tapes := A.tapes
  time := A.time
  machine := {initial := A.machine.initial, tr := fun q inp w ans bit =>
    QFetch.relab id (A.machine.tr q inp w (fun o => ans o.castSucc) bit)}

theorem extend_run (A : Machine 1) {σ : Type} (O : Fin 2 × W → StateT σ PMF W) (x : W) (s : σ) :
    (extend A).runWith O x s = A.runWith (fun q => O (q.1.castSucc,q.2)) x s := by
  let c := A.machine.initialConfig x
  let ch : Channel Bool := (extend A).machine.initialConfig x |>.channels (Fin.last 1)
  have eq : (extend A).machine.initialConfig x = QFetch.embC id ch c := by
    apply Config.ext
    · rfl
    · funext i; refine Fin.lastCases ?_ (fun o => ?_) i
      · change ch = QFetch.liftL ch c.channels (Fin.last 1); rw [QFetch.liftL_last]
      · change _ = QFetch.liftL ch c.channels o.castSucc; rw [QFetch.liftL_castSucc];rfl
  have h := QFetch.lawA_relab id ch A.machine (extend A).machine (fun _ _ _ _ _ => rfl) O A.time c s
  rw [Machine.runWith,Machine.runWith,MultiTapePTM.runOracle_eq_map,MultiTapePTM.runOracle_eq_map,
    ProbOracleComp.runWith_map,ProbOracleComp.runWith_map,eq,show (extend A).time=A.time from rfl]
  apply (congrArg (PMF.map (Prod.map (fun final => final.tapes.output) id)) h).trans
  rw [PMF.map_comp]; rfl

theorem extend_cost (A : Machine 1) : (extend A).cost ≤ 9*A.cost := by
  change A.time + 6*A.states*3^A.tapes*3^2*Machine.entryBits A.tapes A.states 2 ≤
    9*(A.time + 6*A.states*3^A.tapes*3^1*Machine.entryBits A.tapes A.states 1)
  have h : Machine.entryBits A.tapes A.states 2 ≤ 3*Machine.entryBits A.tapes A.states 1 := by
    unfold Machine.entryBits; rw [show Nat.size 2=2 by decide,show Nat.size 1=1 by decide];omega
  have ht := Nat.mul_le_mul_left (6*A.states*3^A.tapes*3^2) h
  nlinarith

def space (p : Params) : Cipher.Params := ⟨p.secBits,0,p.msgLens⟩
theorem answer (p : Params) (I : Impl sig) (b : Bool) (pk q : W) :
    encAnswer p (dummy I) b pk q = (CPACipher.lorPair (space p) b q).map (enc p I pk) := by
  unfold encAnswer CPACipher.lorPair
  cases hh : decodeArgs 2 q with
  | none => rfl
  | some xs =>
    obtain _|⟨a,_|⟨v,_|⟨z,xs⟩⟩⟩ := xs <;> try rfl
    change (if IsMsg p a ∧ IsMsg p v ∧ a.length=v.length then _ else _) =
      (if IsMsg p a ∧ IsMsg p v ∧ a.length=v.length then some (if b then v else a) else (none : Option W)).map _
    by_cases h : IsMsg p a ∧ IsMsg p v ∧ a.length=v.length <;> simp [h,encrypt]

noncomputable def relay (p : Params) (I : Impl sig) (A : Machine 2) :=
  RejectionCPA.machine (space p) true (I.machine Alg.enc).time A
def mark (L : List W) := (L.reverse,decide (L≠[]))

theorem ss_step (p : Params) (I : Impl sig) (pk sk : W) (b : Bool) (q : Fin 2 × W) (L : List W) :
    RejectionRouter.route true (RejectionRouter.cpaRequest (space p)) (ssOracle p I b pk) q (mark L) =
      (ccaOracle p (dummy I) true b pk sk q L).map fun r => (r.1,mark r.2) := by
  by_cases he : q.1=encOp
  · simp only [RejectionRouter.route,ccaOracle,he,encOp,ite_true,mark,List.reverse_eq_nil_iff]
    by_cases hL : L=[]
    · subst L
      simp only [List.reverse_nil,ne_eq,not_true_eq_false,decide_false,and_false,ite_false,
        RejectionRouter.request_eq (space p) b,ssOracle,Bool.false_eq_true,answer]
      have ha : encAnswer p I b pk q.2 = encAnswer p (dummy I) b pk q.2 := rfl
      cases hz : CPACipher.lorPair (space p) b q.2 <;> simp [ha,answer,hz,PMF.map_comp,Function.comp_def]
    · simp [hL]
  · have h0 : q.1≠0 := he
    simp only [RejectionRouter.route,h0,ite_false,ccaOracle,he,mark,RejectionRouter.rejectWord,List.mem_reverse]
    by_cases hm : q.2∈L <;> simp [hm,reject_law,decodeResult,encResult]

theorem ss (p : Params) (I : Impl sig) (A : Machine 2) (b : Bool) :
    outputsOne (oneChannelExp p I (ssOracle p I) false b (relay p I A)) =
      outputsOne (ccaExp p (dummy I) true b A) := by
  have h : oneChannelExp p I (ssOracle p I) false b (relay p I A) =
      (ccaExp p (dummy I) true b A).map fun r => (r.1,(mark r.2).2) := by
    unfold oneChannelExp ccaExp
    rw [PMF.map_bind,keys]
    congr 1
    funext k
    have hb (w : W) (u : Bool) (r : W × Bool) (hr : r∈(ssOracle p I b k.1 (0,w) u).support) :
        r.1.length ≤ (I.machine Alg.enc).time+1 := by
      unfold ssOracle at hr
      split at hr
      · obtain rfl := (PMF.mem_support_pure_iff ..).mp hr;simp
      · split at hr
        next μ hm =>
          obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
          change encAnswer p (dummy I) b k.1 w=some μ at hm
          rw [answer] at hm
          cases hh : CPACipher.lorPair (space p) b w <;> simp_all
          subst μ
          exact (ElGamalR.length_out1_le I Alg.enc _ _ _ hc).trans (Nat.le_succ _)
        next => obtain rfl := (PMF.mem_support_pure_iff ..).mp hr;simp
    have hd (u : Bool) : ssOracle p I b k.1 (0,[]) u = PMF.pure ([],u) := by
      have he : decodeArgs 2 [] = none := by
        cases hz : decodeArgs 2 [] with
        | none => rfl
        | some xs =>
          obtain ⟨a,c,_,hl⟩ := PRFMAC.TapeRed.decodeArgs_two hz
          have hlen := congrArg List.length hl
          rw [PRFMAC.length_two] at hlen; simp at hlen
      cases u <;> simp [ssOracle,encAnswer,he]
    have hr := OneShot.runWith_relabel _ _ (mark) (ss_step p I k.1 k.2 b) (A.machine.runOracle A.time (view p k.1)) []
    rw [relay,RejectionCPA.run _ _ _ _ _ hb hd]
    change ((ProbOracleComp.runWith _ _ (mark [])).map _) = _
    rw [hr,PMF.map_comp]
    rfl
  rw [h,outputsOne,prob,PMF.toOuterMeasure_map_apply];rfl

theorem cpa (p : Params) (I : Impl sig) (A : Machine 1) (b : Bool) :
    outputsOne (oneChannelExp p I (cpaOracle p I) () b A) =
    outputsOne (ccaExp p (dummy I) false b (extend A)) := by
  have h : oneChannelExp p I (cpaOracle p I) () b A =
      (ccaExp p (dummy I) false b (extend A)).map fun r => (r.1,()) := by
    unfold oneChannelExp ccaExp
    rw [PMF.map_bind,keys]
    congr 1; funext k
    rw [extend_run]
    apply OneShot.runWith_relabel _ _ (fun _ : List W => ()) _ _ []
    intro q L
    have he : q.1.castSucc=encOp := by rw [Subsingleton.elim q.1 (0:Fin 1)];rfl
    simp only [ccaOracle,he,ite_true,Bool.false_eq_true,false_and,ite_false,cpaOracle]
    change (match encAnswer p I b k.1 q.2 with | some μ => _ | none => _) = _
    cases hz : encAnswer p I b k.1 q.2 <;> simp [show encAnswer p (dummy I) b k.1 q.2 = _ from hz,PMF.map_comp,Function.comp_def]
  rw [h,outputsOne,prob,PMF.toOuterMeasure_map_apply];rfl

end Foundations.PKE.PublicEmbedding
