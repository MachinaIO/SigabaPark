import Definitions.Def_Foundations_ROMDomain
import Definitions.Def_Foundations_ROMSignature
import Definitions.Def_Foundations_FDHClosedSimulator

/-! # Sampling the entire bounded hash domain in the signature experiment
Every bounded word has one canonical address, including the empty word. Public
and private calls share that address. An overlength input has a deterministic
empty reply. The eager function is challenger randomness. -/
namespace Foundations.FDHWholeOracle
open SigabaNeo Cslib ROM
abbrev Address (n : ℕ) := (j : Fin (n+1)) × BitString j.val
def code (n : ℕ) : Address n ↪ Word where
  toFun a := List.ofFn a.2
  inj' := by
    rintro ⟨j,a⟩ ⟨k,b⟩ h
    have e : j=k := Fin.ext (by simpa using congrArg List.length h)
    subst k
    exact congrArg (Sigma.mk j) (List.ofFn_injective h)
abbrev Client (α : Type) := ProbOracleComp (fun _ : Bool × Word => Word) α
noncomputable def call (h : ROM.Params) (q : Bool × Word) :
    ProbOracleComp (fun _ : Address h.maxInput => Word) Word :=
  if fit : q.2.length≤h.maxInput then
    ProbOracleComp.query ⟨⟨q.2.length,by omega⟩,PRF.wordFun q.2.length q.2⟩
  else pure []

noncomputable def host (h : ROM.Params) (q : Bool × Word) : Game Word := ROM.hash h q.1 q.2
noncomputable def read (h : ROM.Params) (f : Address h.maxInput → BitString h.outLen) (q : Bool × Word) : Word :=
  if fit : q.2.length≤h.maxInput then
    List.ofFn (f ⟨⟨q.2.length,by omega⟩,PRF.wordFun q.2.length q.2⟩)
  else []

noncomputable def eager {α : Type} (h : ROM.Params) (C : Client α) :=
  (Probability.PMF.pi (fun _ : Address h.maxInput => Probability.PMF.uniformOfFintype (BitString h.outLen))).bind
    fun f => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
      (fun q => PMF.pure (read h f q))) C

theorem exchange {α : Type} (h : ROM.Params) (C : Client α) :
    (ProbOracleComp.runWith (host h) C empty).map Prod.fst=eager h C := by
  let raw := fun q : Address h.maxInput => ROM.hash h false (code h.maxInput q)
  let H := fun q s => ProbOracleComp.runWith raw (call h q) s
  let proj := fun (q : Bool × Word) (t : Table) =>
    if q.2.length≤h.maxInput then Cslib.memoize (fun _ => uniformWord h.outLen) q.2 t else PMF.pure ([],t)
  have e (q : Bool × Word) (s : ROM.State) :
      ((host h q s).map (Prod.map id State.table))=proj q s.table := by
    simpa [host,proj,FDHClosedSimulator.projection] using FDHClosedSimulator.erase h q.1 (0,q.2) s
  have k (q : Bool × Word) (s : ROM.State) :
      ((H q s).map (Prod.map id State.table))=proj q s.table := by
    by_cases fit : q.2.length≤h.maxInput
    · simp only [H,call,dif_pos fit,ProbOracleComp.runWith_query]
      change (ROM.hash h false (PRF.funWord (PRF.wordFun q.2.length q.2)) s).map _ = _
      rw [PRF.funWord_wordFun]
      exact e (false,q.2) s
    · simp [H,call,fit,proj,ProbOracleComp.runWith_pure]
  have eq := (ProbOracleComp.runWith_map_state _ proj State.table e C empty).trans
    (ProbOracleComp.runWith_map_state _ proj State.table k C empty).symm
  have ev := congrArg (PMF.map Prod.fst) eq
  simp only [PMF.map_comp,Function.comp_def,Prod.map_fst,id_eq] at ev
  apply ev.trans
  have h0 := ROM.lazy_eq_eager h (code h.maxInput) (fun i => by change (List.ofFn i.2).length ≤ _;rw [List.length_ofFn];exact Nat.le_of_lt_succ i.1.isLt)
    false (ProbOracleComp.simulate (call h) C)
  rw [ProbOracleComp.runWith_simulate] at h0
  apply h0.trans
  unfold eager
  apply congrArg (PMF.bind _)
  funext f
  rw [ProbOracleComp.interpret_simulate]
  congr 2
  funext q
  by_cases fit : q.2.length≤h.maxInput <;>
    simp [call,read,fit,ProbOracleComp.query,OracleComp.interpret_query,OracleComp.interpret_pure,
      OracleComp.sumHandler]
end Foundations.FDHWholeOracle
