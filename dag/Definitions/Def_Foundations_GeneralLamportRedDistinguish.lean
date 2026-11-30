import Definitions.Def_Foundations_GeneralLamportRedScore
import Definitions.Def_Foundations_GeneralLamportRedExperiments
import Definitions.Def_Foundations_GeneralLamportRedTable

/-! A complete clocked PRF distinguisher. Its public-table simulation includes
every native adversary, malformed outputs and all signing requests. -/
namespace Foundations.GeneralLamport.Native.RedDistinguish
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GGMHM GlueP
open RedScore (N pk dummy emptyState)
open ShamirRoot
set_option maxRecDepth 8192

abbrev W := List Bool
noncomputable def clamp (a : Config) : Stage := ⟨truncMP (N a),_,cost_truncMP _⟩
noncomputable def decode (a : Config) : Stage := ⟨LamportPostU.decodeM (N a),_,
  cost_pM_le _ (LamportPostU.lf_safe _) _⟩
noncomputable def finish (a : Config) := seq (clamp a) (seq (decode a)
  (seq (first (4*N a+10) (Candidate.machine a (4*N a+10))) (RedScore.backend a)))

theorem token (a : Config) (log : Log) (hi : Position.inv a log) (m : W) :
    true::m ≠ RedHandler.tok log ↔ m∉log.map Prod.fst := by
  obtain _|⟨z,_|⟨v,vs⟩⟩ := log
  · simp [RedHandler.tok]
  · simp [RedHandler.tok]
  · have h := hi.1;simp at h

theorem skey (a : Config) (ys : List W) (hl : ys.length=a.ids.length)
    (hw : ∀ y∈ys,y.length=a.p.outLen) : (pk a ys).length=RedHandler.pubLimit a := by
  simp [pk,RedHandler.pubLimit,PRFMAC.length_two,Glue.length_encodeTuple_eq _ _ hw,hl]

open Classical in
theorem text_score (a : Config) (ys : List W) (m s : W) (hm : Signature.IsMsg a.q m) (log : Log) :
    score a ys (encodeTuple [m,s],log)=decide (Accepts a.p.outLen a.f (a.targets ys m) s ∧ m∉log.map Prod.fst) := by
  unfold score
  have he : decodeArgs 2 (encodeTuple [m,s])=some [m,s] := Lamport.decodeArgs_encodeTuple [m,s]
  rw [he];simp [hm]

open Classical in
theorem small (a : Config) (ys : List W) (hy : ys.length=a.ids.length) (hw : ∀ y∈ys,y.length=a.p.outLen)
    (o st xs t : W) (hp : st.length≤RedHandler.L a)
    (hstate : (if st=[] then emptyState a else st)=RedHandler.state (pk a ys) xs t)
    (hx : xs.length≤Candidate.width a) (ht : t.length≤a.v+1) (hl : o.length+2*st.length≤N a) :
    let v := Candidate.value a o
    ∃ m s : W, v=encodeTuple [m,s] ∧ Signature.IsMsg a.q m ∧
      (seq (first (4*N a+10) (Candidate.machine a (4*N a+10))) (RedScore.backend a)).M.run
        (encodeTuple [o,st])=PMF.pure [decide (Accepts a.p.outLen a.f (a.targets ys m) s ∧ true::m≠t)] := by
  classical
  obtain ⟨m,s,he,hm,hs⟩ := Candidate.valid_value a o
  refine ⟨m,s,he,hm,?_⟩
  have hc := carried (4*N a+10) (Candidate.machine a (4*N a+10)) o (Candidate.value a o) [st]
    (by simp [PRFMAC.length_two];omega) (Candidate.machine_run _ _ _ (by omega))
  rw [he] at hc
  rw [followed _ _ _ _ hc]
  have hpk := skey a ys hy hw
  have hm' := a.bounded _ hm
  have HB : a.v≤RedHandler.L a := by unfold RedHandler.L;omega
  have HC : RedHandler.pubLimit a≤RedHandler.L a := by unfold RedHandler.L;omega
  apply RedScore.backend_run a ys hy hw m s xs t hm st hstate
  · simp [PRFMAC.length_two,N];omega
  · simp [encodeTuple_cons,encodeTuple_nil,N];omega

theorem finish_run (a : Config) (ys : List W) (hy : ys.length=a.ids.length) (hw : ∀ y∈ys,y.length=a.p.outLen)
    (o : W) (xs : List W) (hx : (encodeTuple xs).length≤Candidate.width a)
    (log : Log) (hi : Position.inv a log) :
    (finish a).M.run (pairOut o (RedInline.enc (pk a ys) xs log))=PMF.pure [score a ys (o,log)] := by
  classical
  let st := RedInline.enc (pk a ys) xs log
  have hl := RedHandler.token_len a log hi
  have hp := skey a ys hy hw
  have hs : st.length≤RedHandler.L a := by
    simp [st,RedInline.enc,RedHandler.state,PRFMAC.length_three,RedHandler.L,Candidate.width,RedTable.width] at *;omega
  have hn : st≠[] := by intro h;have := congrArg List.length h;simp [st,RedInline.enc,RedHandler.state,PRFMAC.length_three] at this
  rw [finish,followed _ _ _ _ (run_truncMP (N a) (pairOut o st))]
  by_cases h : (pairOut o st).length≤N a
  · simp only [Glue.cut,h,ite_true,id_eq]
    rw [followed _ _ _ _ (LamportPostU.safe_run _ _ _ h)]
    obtain ⟨m,s,he,hm,hv⟩ := small a ys hy hw o st (encodeTuple xs) (RedHandler.tok log) hs
      (by rw [if_neg hn];rfl) hx hl (by rw [LamportR.length_pairOut] at h;omega)
    rw [hv,← Candidate.score_value a ys hy o log,he,text_score _ _ _ _ hm]
    by_cases h₁ : Accepts a.p.outLen a.f (a.targets ys m) s <;> by_cases h₂ : m∉log.map Prod.fst <;> simp_all only [token a log hi, and_true, and_false, true_and, false_and, decide_true, decide_false]
  · simp only [Glue.cut,h,ite_false]
    rw [followed _ _ _ _ (LamportPostU.safe_nil _)]
    have h₀ : Candidate.fitsOut a o=false := by
      apply Bool.eq_false_iff.mpr
      intro ok
      obtain ⟨m,s,rfl,hm,hw⟩ := (Candidate.iff_valid ..).1 ok
      have := a.bounded _ hm
      rw [LamportR.length_pairOut,PRFMAC.length_two] at h
      have hv : a.v≤RedHandler.L a := by unfold RedHandler.L;omega
      unfold N at h;omega
    let d := dummy a
    have dl : d.length=a.ids.length := by simp [d,dummy]
    have dw : ∀ x∈d,x.length=a.p.outLen := by intro x hx;obtain rfl := List.eq_of_mem_replicate hx;simp [VerifyPack.fill]
    obtain ⟨m,s,he,hm,hv⟩ := small a d dl dw [] [] [] [] (by simp) (by simp [emptyState,d]) (by simp) (by simp) (by simp)
    have empty : Candidate.fitsOut a []=false := by
      apply Bool.eq_false_iff.mpr
      rintro h
      obtain ⟨m,s,he,_,_⟩ := (Candidate.iff_valid ..).mp h
      have e := congrArg List.length he;simp [PRFMAC.length_two] at e
    have pair : [a.m0,Candidate.badSig a]=[m,s] := encodeTuple_injective (by
      simpa [Candidate.value,empty,Candidate.fallback] using he)
    obtain ⟨rfl,hss⟩ := List.cons.inj pair
    obtain ⟨rfl,_⟩ := List.cons.inj hss
    rw [hv,Candidate.score_invalid _ _ hy _ _ h₀]
    simp [Candidate.bad a d dl]

noncomputable def processor (a : Config) (A : Machine 1) :=
  (RedTable.start a).M.andThenLin ((RedInline.machine a none A).andThenLin (finish a).M)

theorem kept (a : Config) (A : Machine 1) (ans : W→W) (pk : W) (r : W×Log)
    (hr : r∈(A.runWith (Position.withAnswer a ans) pk []).support) : Position.inv a r.2 :=
  ProbOracleComp.runWith_invariant _ _ (Position.inv_step a ans) (A.machine.runOracle A.time pk)
    [] ⟨by simp,by simp⟩ r.1 r.2 hr

theorem compose_run (M B C : Machine) (x y : W) (d : PMF (W×Log)) (f : W×Log→W)
    (g : W×Log→Bool) (hM : M.run x=PMF.pure y) (hB : B.run y=d.map f)
    (hC : ∀ r∈d.support,C.run (f r)=PMF.pure (encBit (g r))) :
    (M.andThenLin (B.andThenLin C)).run x=(d.map g).map encBit := by
  rw [Machine.run_andThenLin,hM,PMF.pure_bind,Machine.run_andThenLin,hB,PMF.bind_map,PMF.map_comp,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support;exact hC

theorem table_law (a : Config) (A : Machine 1) : Ports.TableLaw a A (processor a A) := by
  intro vs hl hw
  let xs : Position.Idx a→W := fun j => vs.get (j.cast hl.symm)
  have vsEq : List.ofFn xs=vs := by
    apply List.ext_getElem (by simp [hl]);intro i hi hj;simp [xs]
  have wx (i : Position.Idx a) : (xs i).length=a.p.outLen := hw _ (List.get_mem ..)
  let ys := vs.map a.f
  have hy : ys.length=a.ids.length := by simp [ys,hl]
  have wy : ∀ y∈ys,y.length=a.p.outLen := by intro y h;obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h;exact a.images _ (hw _ hx)
  have run := RedInline.run a none A xs wx (pk a ys) (skey a ys hy wy).le
  rw [vsEq] at run
  have e : Position.withAnswer a (RedHandler.ans a none xs)=oracle a vs := by funext q log;simp [RedHandler.ans,Position.withAnswer,Position.answer,oracle,vsEq]
  unfold processor
  change _=((A.runWith (oracle a vs) (pk a ys) []).map (score a ys)).map encBit
  rw [← e]
  apply compose_run _ _ _ _ _ _ (fun r => pairOut r.1 (RedInline.enc (pk a ys) vs r.2)) _
    (RedTable.start_run a vs hl hw) run
  intro r hr
  have hi := kept a A _ (pk a ys) r hr
  exact finish_run a ys hy wy r.1 vs (by simp [Candidate.width,RedTable.width,Glue.length_encodeTuple_eq _ _ hw,hl]) r.2 hi

end Foundations.GeneralLamport.Native.RedDistinguish
