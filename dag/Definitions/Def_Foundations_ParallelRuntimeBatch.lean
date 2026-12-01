import Definitions.Def_Foundations_ParallelRuntimeQuery

/-! A single native oracle program scans a runtime batch of PMAC addresses. -/
namespace Foundations.ParallelRuntimeBatch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM GlueP
open ParallelRuntimeQuery (W state prepare save data cap pins routine)
abbrev Scan := Store 7 → ProbOracleComp (fun _ : Fin 1 × W => W) (Store 7)
def step (d n : ℕ) : Scan := fun s =>
  (fun t => state (s 0) (if s 2=[] then s 1 else s 1++t.take n) ((s 2).drop d)) <$>
    ProbOracleComp.query (0,(s 2).take d)
def Good (C : ℕ) (s : Store 7) := ∃ q a rem : W,s=state q a rem ∧ q.length≤C ∧ a.length≤C ∧ rem.length≤C

theorem round (C d n : ℕ) : SRuns (routine C d n).machine (routine C d n).time (Good C) (step d n) := by
  rintro z ⟨q,a,rem,rfl,hq,ha,hr⟩
  let x := state q a rem
  let y := data q a rem d n
  let P := XProg.prog (prepare d n)
  let R := XProg.prog (save n)
  let Q := fun (_ : Store 7) => rem.take d
  have f := ParallelRuntimeQuery.flags d n
  have hp : P.law x=PMF.pure y := by
    simp [P,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ f.2.1,x,y,ParallelRuntimeQuery.prep]
  have hpEval : (P.denote x).eval = PMF.pure y := hp
  have first := (SRuns.lift (ops':=1) (srunsProg P (wf_of_lf _ f.1) (fun _ => cap C d n))).mono le_rfl
    (P':=fun z => z=x) (by rintro _ rfl i;fin_cases i <;> simp [x,state,Inline.layout,cap] <;> omega)
  have second := (srunsQuery (0:Fin 1) pins n d Q).mono le_rfl (P':=fun z => z=y)
    (by rintro _ rfl; exact ⟨rfl,List.length_take_le ..,rfl,rfl⟩)
  have firstTwo := first.seq second (by rintro _ rfl z hz;have := supp_sample hz;simpa [hpEval] using this)
  have full := firstTwo.seq ((srunsProg R (wf_of_lf _ f.2.2.1) (fun _ => cap C d n)).lift (ops':=1)) (by
    rintro _ rfl z hz
    obtain ⟨u,hu,hz⟩ := supp_bind hz
    have h' := supp_sample hu
    rw [hpEval,PMF.mem_support_pure_iff] at h'
    subst u
    obtain ⟨w,_,rfl⟩ := supp_map hz
    intro i
    simp only [Prod.map_fst] at *
    rw [show pins tOut=(3:Fin 7) from rfl]
    fin_cases i <;> simp [y,data,state,Inline.layout,cap,apply_ite List.length] <;> (try split) <;> (try simp_all) <;> omega)
  apply GGMRoutine.sruns_congr full _ x rfl
  rintro _ rfl σ O u
  simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,hpEval,PMF.pure_map,PMF.pure_bind,
    ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,PMF.bind_map,Function.comp_apply,step]
  change ((O (0,rem.take d) u).bind _)=(O (0,rem.take d) u).map _
  rw [←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _);funext z
  simp only [Function.comp_apply,R,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ f.2.2.2,ProbComp.eval_pure,PMF.pure_map]
  rcases z with ⟨w,u⟩
  simp only [Prod.map, id_eq]
  rw [show pins tOut=(3:Fin 7) from rfl,show y=data q a rem d n from rfl,ParallelRuntimeQuery.post _ _ _ _ _ _ (List.length_take_le ..)]
  rfl

def rounds (d n : ℕ) : ℕ → Scan
  | 0 => fun s => pure s
  | j+1 => fun s => step d n s >>= rounds d n j
noncomputable def batch (C d n : ℕ) : ℕ → Relay.FwdRoutine 7 1
  | 0 => fwdF (liftOps (ops':=1) (XProg.prog (Prog.nop (1:Fin 7))).compile)
      ((Prog.nop (1:Fin 7)).timeBoundT (fun _ => C))
  | j+1 => let r := routine C d n
           let b := batch C d n j
           fwdF (r.machine.seq b.machine) (r.time+b.time)
def Space (C n j : ℕ) (s : Store 7) := ∃ q a rem : W,s=state q a rem ∧ q.length≤C ∧ a.length+j*n≤C ∧ rem.length≤C

theorem scan (C d n j : ℕ) : SRuns (batch C d n j).machine (batch C d n j).time (Space C n j) (rounds d n j) := by
  induction j with
  | zero =>
    let P := Prog.nop (1:Fin 7)
    have a := ((srunsProg (.prog P) (wf_of_lf _ (by trivial)) (fun _ => C)).lift (ops':=1)).mono le_rfl
      (P':=Space C n 0) (by rintro _ ⟨q,a,r,rfl,hq,ha,hr⟩ i;fin_cases i <;> simp_all [state,Inline.layout])
    apply GGMRoutine.sruns_congr a
    intro x hx σ O u
    simp [P,rounds,ProbOracleComp.runWith_sample,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ (by rfl : (Prog.nop (1:Fin 7)).CoinFree),run_nop,ProbOracleComp.runWith_pure]
  | succ j ih =>
    have a := (round C d n).mono le_rfl (P':=Space C n (j+1)) (by
      rintro _ ⟨q,b,r,rfl,hq,hb,hr⟩;exact ⟨q,b,r,rfl,hq,by omega,hr⟩)
    apply a.seq ih
    rintro _ ⟨q,b,r,rfl,hq,hb,hr⟩ z hz
    obtain ⟨w,_,rfl⟩ := supp_map hz
    refine ⟨q,if r=[] then b else b++w.take n,r.drop d,rfl,hq,?_,?_⟩
    · rw [Nat.succ_mul] at hb;split <;> simp_all <;> omega
    · simp;omega
end Foundations.ParallelRuntimeBatch
