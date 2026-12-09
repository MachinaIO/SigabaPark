import Definitions.Def_Foundations_ParallelRuntimeBatch
import Definitions.Def_Foundations_ParallelOffsetCompiler

/-! A native adaptive inner-query reducer. The per-message request supplies every block address at runtime. -/
namespace Foundations.ParallelRuntimeVector
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM GlueP
open ParallelRuntimeQuery (W state)
open ParallelRuntimeBatch (rounds batch step Space)
def init : Prog 7 := .prim (.copy 2 0)
def close : Prog 7 := .prim (.clear 2)
noncomputable def localH (p : Prog 7) (C : ℕ) : Relay.FwdRoutine 7 1 :=
  fwdF (liftOps (ops':=1) (XProg.prog p).compile) (p.timeBoundT (fun _ => C))
noncomputable def seqH (a b : Relay.FwdRoutine 7 1) : Relay.FwdRoutine 7 1 := fwdF (a.machine.seq b.machine) (a.time+b.time)
def cap (T n j : ℕ) := T+j*n+1
private theorem localRun (P : Prog 7) (h : P.LoopFree) (C : ℕ) :
    SRuns (localH P C).machine (localH P C).time (fun s => Fits s (fun _ => C))
      (fun s => ProbOracleComp.sample ((XProg.prog P).denote s)) :=
  (srunsProg (.prog P) (wf_of_lf _ h) (fun _ => C)).lift

def bytes (d n : ℕ) (g : W → W) : ℕ → W → W
  | 0,_ => []
  | j+1,r => (if r=[] then [] else (g (r.take d)).take n)++bytes d n g j (r.drop d)
theorem size (d n j : ℕ) (g : W → W) (q : W) : (bytes d n g j q).length≤j*n := by
  induction j generalizing q with
  | zero => simp [bytes]
  | succ j ih => rw [bytes,List.length_append,Nat.succ_mul]
                 rw [Nat.add_comm (j*n) n];exact Nat.add_le_add (by split <;> simp) (ih _)
noncomputable def host (g : W → W) (q : Fin 1 × W) (u : Unit) := PMF.pure (g q.2,u)
theorem playback (d n j : ℕ) (g : W → W) (q a r : W) :
    ProbOracleComp.runWith (host g) (rounds d n j (state q a r)) () =
      PMF.pure (state q (a++bytes d n g j r) (r.drop (j*d)),()) := by
  induction j generalizing a r with
  | zero => simp [rounds,bytes,ProbOracleComp.runWith_pure]
  | succ j ih =>
    simp only [rounds,step,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,host,PMF.pure_map,PMF.pure_bind]
    change ProbOracleComp.runWith _ (rounds d n j (state q (if r=[] then a else a++(g (r.take d)).take n) (r.drop d))) ()=_
    rw [ih,bytes,List.drop_drop,Nat.succ_mul,Nat.add_comm d]
    split <;> simp [*,List.append_assoc]

noncomputable def port (T d n j : ℕ) :=
  let C := cap T n j
  seqH (seqH (localH init C) (batch C d n j)) (localH close C)
theorem native (T d n j : ℕ) (g : W → W) (q : W) (hq : q.length≤T) :
    Relay.FwdRuns (host g) (port T d n j) (Inline.layout q [] [])
      (fun u => PMF.pure (Inline.layout q (bytes d n g j q) [],u)) := by
  let C := cap T n j
  let x := state q [] []
  have cf (z : Store 7) : (XProg.prog init).law z=PMF.pure (init.run z) := by
    simp [XProg.law,XProg.denote,denote_eq_run_of_coinFree _ (by rfl : init.CoinFree)]
  have cf' (z : Store 7) : (XProg.prog close).law z=PMF.pure (close.run z) := by
    simp [XProg.law,XProg.denote,denote_eq_run_of_coinFree _ (by rfl : close.CoinFree)]
  have start : init.run x=state q [] q := by funext i;fin_cases i <;> rfl
  have first := (localRun init (by trivial) C).mono le_rfl (P':=fun z => z=x)
    (by rintro _ rfl i;fin_cases i <;> simp [x,state,Inline.layout,C,cap] <;> omega)
  have ab := first.seq (ParallelRuntimeBatch.scan C d n j) (by
    rintro _ rfl z hz
    have h := supp_sample hz
    change z∈((XProg.prog init).law x).support at h
    rw [cf,start,PMF.mem_support_pure_iff] at h
    exact ⟨q,[],q,h,by dsimp [C,cap];omega,by simp [C,cap];omega,by dsimp [C,cap];omega⟩)
  have finalFit (i : ℕ) (z : Store 7) (h : Space C n i z) (y : Store 7) (hy : Supp (rounds d n i z) y) :
      Fits y (fun _ => C) := by
    induction i generalizing z y with
    | zero =>
      obtain ⟨q,a,r,rfl,hq,ha,hr⟩ := h
      obtain ⟨σ,O,u,v,hy⟩ := hy
      rw [rounds,ProbOracleComp.runWith_pure,PMF.mem_support_pure_iff] at hy
      have eq := congrArg Prod.fst hy
      change y=state q a r at eq;subst y
      intro k;fin_cases k <;> simp_all [state,Inline.layout]
    | succ i ih =>
      obtain ⟨q,a,r,rfl,hq,ha,hr⟩ := h
      obtain ⟨m,hm,hy⟩ := supp_bind hy
      obtain ⟨w,_,rfl⟩ := supp_map hm
      apply ih _ _ _ hy
      refine ⟨q,if r=[] then a else a++w.take n,r.drop d,rfl,hq,?_,?_⟩
      · rw [Nat.succ_mul] at ha;split <;> simp_all <;> omega
      · simp;omega
  have all := ab.seq (localRun close (by trivial) C) (by
    rintro _ rfl y hy
    obtain ⟨u,hu,hy⟩ := supp_bind hy
    have h := supp_sample hu
    change u∈((XProg.prog init).law x).support at h
    rw [cf,start,PMF.mem_support_pure_iff] at h;subst u
    exact finalFit j _ ⟨q,[],q,rfl,by dsimp [C,cap];omega,by simp [C,cap];omega,by dsimp [C,cap];omega⟩ y hy)
  have r := fwdRuns_of_sruns (host g) _ _ all x rfl
  convert r using 1 <;> try rfl
  funext u;cases u
  simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,PMF.bind_bind]
  have initEval : ((XProg.prog init).denote x).eval=PMF.pure (state q [] q) := (cf x).trans (congrArg PMF.pure start)
  rw [initEval,PMF.pure_map,PMF.pure_bind]
  change PMF.pure _=(ProbOracleComp.runWith _ (rounds d n j (state q [] q)) ()).bind _
  rw [playback,PMF.pure_bind]
  simp only [ProbOracleComp.runWith_sample]
  change PMF.pure _=(((XProg.prog close).law _).map _)
  rw [cf',PMF.pure_map]
  congr 2;funext i;fin_cases i <;> rfl

noncomputable def machine (d n j : ℕ) (A : Machine 1) :=
  let H := port A.time d n j
  InlineFwd.fwdMachine (fun _ : Fin 1 => H) A [] H.time (j*n)
theorem law (d n j : ℕ) (A : Machine 1) (g : W → W) (x : W) :
    (machine d n j A).runWith (host g) x ()=A.runWith (host (bytes d n g j)) x () := by
  let O := host (bytes d n g j)
  let J : Fin 1 × W → StateT (Unit × Unit) PMF W := fun q st => PMF.pure (bytes d n g j q.2,st)
  have r := InlineFwd.runWith_fwdMachine (fun _ : Fin 1 => port A.time d n j) A [] _ _ (host g) (fun _ : Unit => [])
    (fun _ => True) J (fun _ => le_rfl) (by
      intro o q s hq hs;cases s;simpa [J] using native A.time d n j g q hq)
    (by intro o q s t hq hs z hz;rw [PMF.mem_support_pure_iff] at hz;subst z;exact ⟨trivial,size ..⟩) () trivial rfl x ()
  rw [show (machine d n j A).runWith _ _ _=_ from r]
  have eq := Relay.runWith_stateMap O J (fun u => ((),u)) (fun q u => by simp [O,J,host]) (A.machine.runOracle A.time x) ()
  unfold Machine.runWith
  rw [eq,PMF.map_comp];exact PMF.map_id _
theorem budget (d n j : ℕ) (A : Machine 1) :
    let H := port A.time d n j
    (machine d n j A).cost ≤ InlineFwd.fwdFactor0 (fun _ : Fin 1 => H) H.time (j*n) 0*
      InlineFwd.wsFactor 0*A.cost :=
  InlineFwd.cost_fwdMachine_le ..
end Foundations.ParallelRuntimeVector
