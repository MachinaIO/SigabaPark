import Definitions.Def_Foundations_CramerShoup_RedRecorderStep

/-! # The installed TCR core returns the collision recorder's witness -/
namespace Foundations.CSM.TCRCore
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode SeedTrace CramerShoup
variable (C : Comp)
noncomputable def oracle (b : Bool) (p : Seed) := WitnessDriver.coreOracle (RecorderStep.O C b p) Prod.fst
noncomputable def actual {U : Type} (host : Fin 1 × Word → StateT U PMF Word) (b : Bool) (t : ℕ) :
    Fin 4 × Word → StateT (Word × U) PMF Word :=
  fun (i,q) => Installed.oracle (RedTables.tcr b) C t host (i.castSucc.castSucc,q)
noncomputable def repr {U : Type} (p : Seed) (u : U) (l : Log) := (pack C false p l,u)

theorem preserve (b : Bool) (t : ℕ) (p : Seed) (v : Valid C false t p)
    (q : Fin 4 × Word) (l : Log) (hl : SeedTrace.Fits C l) (a : Word) (l' : Log)
    (h : (a,l') ∈ (oracle C b p q l).support) : SeedTrace.Fits C l' := by
  rcases q with ⟨i,q⟩; fin_cases i
  · exact LogOracle.preserve C false true b t p v (0,q) l hl a l' h
  · exact LogOracle.preserve C false true b t p v (1,q) l hl a l' h
  all_goals change (a,l') ∈ (PMF.pure (_,l)).support at h; rw [PMF.mem_support_pure_iff] at h
            exact (show l' = l from congrArg Prod.snd h) ▸ hl

theorem channel {U : Type} (host : Fin 1 × Word → StateT U PMF Word) (b : Bool) (t : ℕ)
    (p : Seed) (v : Valid C false t p) (u : U) (q : Fin 4 × Word) (l : Log) (hl : SeedTrace.Fits C l) :
    (oracle C b p q l).map (fun z => (z.1,repr C p u z.2)) = actual C host b t q (repr C p u l) := by
  rcases q with ⟨i,q⟩; fin_cases i
  · exact (LogStep.enc C false b t p l v hl q u).symm
  · have h := TrackedStep.tracked C t p l v hl q u
    change (LogOracle.oracle C false true b p (1,q) l).map _ = _
    simp only [LogOracle.oracle,show (1 : Fin 2) ≠ PKE.encOp from by decide,ite_false,PMF.map_comp,Function.comp_def]
    exact h.symm
  · have h := LogStep.service C false t p l v hl .discard q u
    rw [(services C false t p l v hl).2.2] at h
    change (PMF.pure (([] : Word),l)).map _ = _
    rw [PMF.pure_map]; exact h.symm
  · have h := LogStep.service C false t p l v hl .witness q u
    rw [(services C false t p l v hl).2.1] at h
    change (PMF.pure (l.1,l)).map _ = _
    rw [PMF.pure_map]; exact h.symm

theorem run {U : Type} (host : Fin 1 × Word → StateT U PMF Word) (b : Bool) (t : ℕ)
    (p : Seed) (v : Valid C false t p) (u : U) (A : Machine 2) :
    ((WitnessDriver.core C A).runWith (oracle C b p) (view C p) ([],[])).map
      (fun z => (z.1,repr C p u z.2)) =
    (WitnessDriver.core C A).runWith (actual C host b t) (view C p) (repr C p u ([],[])) :=
  ProbOracleComp.runWith_map_state_of_invariant _ _ (repr C p u) (SeedTrace.Fits C) (preserve C b t p v)
    (channel C host b t p v u) ((WitnessDriver.core C A).machine.runOracle _ _) ([],[]) (SeedTrace.empty C)

noncomputable def reference (b : Bool) (p : Seed) :=
  WitnessDriver.coreOracle (RecorderStep.recorder C b p) (fun l => l.2.take (pairLen C))

theorem couple (b : Bool) (t : ℕ) (p : Seed) (v : Valid C false t p) (q : Fin 4 × Word) (l : Log)
    (hl : SeedTrace.Fits C l) :
    (oracle C b p q l).map (fun z => (z.1,RecorderStep.trace z.2)) = reference C b p q (RecorderStep.trace l) := by
  rcases q with ⟨i,q⟩; fin_cases i
  · exact RecorderStep.step C b t p v (0,q) l hl
  · exact RecorderStep.step C b t p v (1,q) l hl
  · exact PMF.pure_map _ _
  · change (PMF.pure (l.1,l)).map _ = PMF.pure (l.1.take (pairLen C),RecorderStep.trace l)
    rw [List.take_of_length_le hl.1,PMF.pure_map]

theorem reference_run (b : Bool) (t : ℕ) (p : Seed) (v : Valid C false t p) (A : Machine 2) :
    ((WitnessDriver.core C A).runWith (oracle C b p) (view C p) ([],[])).map
      (fun z => (z.1,RecorderStep.trace z.2)) =
    (WitnessDriver.core C A).runWith (reference C b p) (view C p) ([],[]) :=
  ProbOracleComp.runWith_map_state_of_invariant _ _ RecorderStep.trace (SeedTrace.Fits C)
    (preserve C b t p v) (couple C b t p v) ((WitnessDriver.core C A).machine.runOracle _ _) ([],[]) (SeedTrace.empty C)

private theorem flag_ref (b : Bool) (t : ℕ) (p : Seed) (v : Valid C false t p) (A : Machine 2)
    (hβ : p.β < C.P.q) (hγ : p.γ < C.P.q)
    (hm : ∀ a b : ℕ, a < C.P.q → b < C.P.q → TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a,C.P.elt b])) :
    (CramerShoup.run C b A p.α p.r p.β p.γ p.k (dqReal C p.α p.r p.β p.γ) (badColl C p.α p.r p.β p.γ)).toOuterMeasure flag ≤
    ((WitnessDriver.core C A).runWith (reference C b p) (view C p) ([],[])).toOuterMeasure
      {z | WinningWitness C p.r.s (WitnessRun.target C p.β p.γ) z.1} := by
  have h := WitnessClip.flag_le_output C p.r p.β p.γ b p.k (LocalDecrypt.localLaw C false p.α p.β p.γ p.r)
    (DecHistory.drop C false p.α p.β p.γ p.r v.group) hβ hγ hm A (view C p)
  have ed : LocalDecrypt.localLaw C false p.α p.β p.γ p.r = csDec C p.r := rfl
  have ec : badColl C 0 p.r p.β p.γ = badColl C p.α p.r p.β p.γ := rfl
  rw [ec] at h
  simpa only [CramerShoup.run,reference,RecorderStep.recorder,view,dqReal,ed] using h

private theorem event {S T : Type} (P : PMF (Word × S)) (Q : PMF (Word × T)) (f : S → T)
    (E : Set Word) (h : P.map (fun z => (z.1,f z.2)) = Q) :
    Q.toOuterMeasure {z | z.1 ∈ E} = P.toOuterMeasure {z | z.1 ∈ E} := by
  rw [← h,PMF.toOuterMeasure_map_apply]; rfl

theorem flag_le (b : Bool) (t : ℕ) (p : Seed) (v : Valid C false t p) (A : Machine 2)
    (hβ : p.β < C.P.q) (hγ : p.γ < C.P.q)
    (hm : ∀ a b : ℕ, a < C.P.q → b < C.P.q → TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a,C.P.elt b])) :
    (CramerShoup.run C b A p.α p.r p.β p.γ p.k (dqReal C p.α p.r p.β p.γ) (badColl C p.α p.r p.β p.γ)).toOuterMeasure flag ≤
    ((WitnessDriver.core C A).runWith (oracle C b p) (view C p) ([],[])).toOuterMeasure
      {z | WinningWitness C p.r.s (WitnessRun.target C p.β p.γ) z.1} := by
  apply (flag_ref C b t p v A hβ hγ hm).trans_eq
  exact event _ _ RecorderStep.trace {a | WinningWitness C p.r.s (WitnessRun.target C p.β p.γ) a} (reference_run C b t p v A)

end Foundations.CSM.TCRCore
