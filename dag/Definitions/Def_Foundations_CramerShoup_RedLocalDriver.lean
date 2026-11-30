import Definitions.Def_Foundations_CramerShoup_RedLogStep

/-! # Executing the DDH and KDF drivers on a sampled seed -/
namespace Foundations.CSM.LocalDriver
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode QueryState SeedTrace CramerShoup
open Installed TableRun
variable (C : Comp)

noncomputable def table (n b : Bool) := if n then RedTables.kdf b else RedTables.ddh b
noncomputable def machine (n b : Bool) := if n then RedTables.kdfM b else RedTables.ddhM b
def length (n : Bool) := if n then redKdfLen C else 3*C.P.width
noncomputable def init (n : Bool) := if n then Ready.kdf C else Ready.ddh C
noncomputable def O (n b : Bool) (t : ℕ) := Installed.oracle (table n b) C t TableRun.empty
noncomputable def runO (n b : Bool) (t : ℕ) : Fin 2 × Word → StateT (Word × Unit) PMF Word :=
  fun (i,q) => O C n b t (i.castSucc.castSucc,q)
noncomputable def repr (n : Bool) (p : Seed) (l : Log) : Word × Unit := (pack C n p l,())

theorem channel (n b : Bool) (t : ℕ) (p : Seed) (v : Valid C n t p) (i : Fin 2) (q : Word)
    (l : Log) (hl : SeedTrace.Fits C l) :
    (LogOracle.oracle C n false b p (i,q) l).map (fun z => (z.1,repr C n p z.2)) =
      runO C n b t (i,q) (repr C n p l) := by
  fin_cases i
  · have h := LogStep.enc C n b t p l v hl q ()
    change (LogOracle.enc C n b p (LogOracle.clip C q) l).map _ = _
    cases n <;> exact h.symm
  · have h := LogStep.dec C n t p l v hl q ()
    have hz : (1 : Fin 2) ≠ PKE.encOp := by decide
    change (LogOracle.oracle C n false b p (1,q) l).map _ = _
    simp only [LogOracle.oracle,hz,ite_false,LogOracle.hit,Bool.false_eq_true,PMF.map_comp,Function.comp_def]
    cases n <;> exact h.symm

theorem game_projection (n b : Bool) (t : ℕ) (p : Seed) (v : Valid C n t p) (A : Machine 2) :
    (A.runWith (runO C n b t) (view C p) (repr C n p ([],[]))).map Prod.fst =
    (CramerShoup.run C b A p.α p.r p.β p.γ p.k (LocalDecrypt.localLaw C n p.α p.β p.γ p.r) (fun _ => False)).map Prod.fst := by
  let X := LogOracle.oracle C n false b p
  let P := A.machine.runOracle A.time (view C p)
  have e := ProbOracleComp.runWith_map_state_of_invariant X (runO C n b t) (repr C n p) (SeedTrace.Fits C)
    (LogOracle.preserve C n false b t p v) (fun (i,q) => channel C n b t p v i q) P ([],[]) (SeedTrace.empty C)
  have g := LogOracle.game_run C n false b t p v A
  change (A.runWith X (view C p) ([],[])).map _ = A.runWith (runO C n b t) (view C p) _ at e
  rw [← e,← g,PMF.map_comp,PMF.map_comp]; rfl

theorem init_run (n b : Bool) (t : ℕ) (x : Word) (hx : x.length ≤ Nb C) :
    O C n b t (3,x) ([],()) = ((init C n t).run x).map (fun w => (([] : Word),TotalReturn.raw C w,())) := by
  have h : x.take (Nb C+1) = x := List.take_of_length_le (by omega)
  cases n <;> change Physical.localO C true _ (Nb C) x [] () = _ <;>
    simp [Physical.localO,Physical.output,Physical.unpack,LocalRoutine.input,h,PMF.map_comp,Function.comp_def,init]

theorem view_run (n b : Bool) (t : ℕ) (p : Seed) (v : Valid C n t p) :
    O C n b t (2,[]) (repr C n p ([],[])) = PMF.pure (view C p,repr C n p ([],[])) := by
  have h := LogStep.service C n t p ([],[]) v (SeedTrace.empty C) Service.Kind.view [] ()
  rw [(services C n t p _ v (SeedTrace.empty C)).1] at h
  cases n <;> exact h

theorem outer_run (n b : Bool) (t : ℕ) (A : Machine 2) (x : Word) :
    (machine n b C t A).run x = ((redDriver C (length C n) A).runWith (O C n b t) x ([],())).map Prod.fst := by
  cases n
  · exact ddh_run C b t A x
  · exact kdf_run C b t A x

theorem seeded (n b : Bool) (t : ℕ) (A : Machine 2) (x : Word) (μ : PMF Seed)
    (hx : x.length = length C n) (hN : x.length ≤ Nb C)
    (hv : ∀ p ∈ μ.support, Valid C n t p)
    (hi : (init C n t).run x = μ.map (fun p => pack C n p ([],[]))) :
    (machine n b C t A).run x = (μ.bind (fun p =>
      CramerShoup.run C b A p.α p.r p.β p.γ p.k (LocalDecrypt.localLaw C n p.α p.β p.γ p.r) (fun _ => False))).map Prod.fst := by
  have hI : O C n b t (3,x) ([],()) = μ.map (fun p => (([] : Word),repr C n p ([],[]))) := by
    rw [init_run C n b t x hN,hi,PMF.map_comp,← PMF.bind_pure_comp,← PMF.bind_pure_comp]
    apply Cslib.Probability.PMF.bind_congr_on_support; intro p hp
    simp only [Function.comp_apply,repr,TotalReturn.raw_id C _ (pack_bound C n t p _ (hv p hp) (SeedTrace.empty C))]
  have viewLen (a z : Word × Word × Unit) (ha : a ∈ (O C n b t (3,x) ([],())).support)
      (hz : z ∈ (O C n b t (2,[]) a.2).support) : z.1.length ≤ redViewLen C := by
    rw [hI,PMF.mem_support_map_iff] at ha; obtain ⟨p,hp,rfl⟩ := ha
    rw [view_run C n b t p (hv p hp),PMF.mem_support_pure_iff] at hz; subst z
    exact (redView_length C p.α p.r (rest_bounds C (hv _ hp).group t (hv _ hp).sampled).1).le
  rw [outer_run,run_redDriver C _ A _ x hx _ (fun a ha z hz => viewLen a z ha hz),hI,PMF.bind_map,PMF.map_bind,PMF.map_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support; intro p hp
  simp only [Function.comp_apply,view_run C n b t p (hv p hp),PMF.pure_bind]
  exact game_projection C n b t p (hv p hp) A

end Foundations.CSM.LocalDriver
