import Definitions.Def_Foundations_ROMDomain

/-! # One eager table for all bounded public and private mask calls
Keys include every length through the stated maximum. Oversized queries
still record their lazy trace but return the empty word. Only the client
output is projected, so that trace difference is harmless. -/
namespace Foundations.OAEPBoundedEager
open SigabaNeo Cslib ROM

abbrev Key (n : ℕ) := Σ l : Fin (n+1),Fin l.val → Bool

def code (n : ℕ) : Key n ↪ Word where
  toFun k := List.ofFn k.2
  inj' := by
    rintro ⟨l,f⟩ ⟨m,g⟩ eq
    have same := congrArg List.length eq
    simp at same
    obtain rfl : l=m := Fin.ext same
    have : f=g := List.ofFn_injective eq
    cases this;rfl

def key (n : ℕ) (x : Word) (h : x.length≤n) : Key n :=
  ⟨⟨x.length,Nat.lt_succ_of_le h⟩,fun i => x[i]⟩

theorem code_key (n : ℕ) (x : Word) (h : x.length≤n) : code n (key n x h)=x := by
  change List.ofFn (fun i : Fin x.length => x[i])=x
  simp

def call (n : ℕ) (q : Bool × Word) : ProbOracleComp (fun _ : Key n => Word) Word :=
  if h : q.2.length≤n then ProbOracleComp.query (key n q.2 h) else pure []

theorem exact_game {α : Type} (p : Params) (P : ProbOracleComp (fun _ : Bool × Word => Word) α) :
    (ProbOracleComp.runWith (fun q : Bool × Word => ROM.hash p q.1 q.2) P empty).map Prod.fst =
      (Probability.PMF.pi (fun _ : Key p.maxInput => Probability.PMF.uniformOfFintype (Fin p.outLen → Bool))).bind
        (fun f => OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle
          (fun k => PMF.pure (List.ofFn (f k)))) (ProbOracleComp.simulate (call p.maxInput) P)) := by
  let tableH := fun (q : Bool × Word) (t : Table) =>
    if q.2.length≤p.maxInput then memoize (fun _ => uniformWord p.outLen) q.2 t else PMF.pure ([],t)
  have erase (q : Bool × Word) (s : State) :
      (ROM.hash p q.1 q.2 s).map (fun r => (r.1,r.2.table))=tableH q s.table := by
    by_cases ok : q.2.length≤p.maxInput
    · simp only [ROM.hash,tableH,ok,ite_true,PMF.map_comp];exact PMF.map_id _
    · cases q with | mk b x => cases b <;> simp [ROM.hash,tableH,ok,record]
  have project (F : Bool × Word → Game Word)
      (he : ∀ q s,(F q s).map (fun r => (r.1,r.2.table))=tableH q s.table) :
      (ProbOracleComp.runWith F P empty).map Prod.fst =
      (ProbOracleComp.runWith tableH P []).map Prod.fst := by
    have h := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_map_state F tableH State.table he P empty)
    simp only [PMF.map_comp] at h
    exact h
  have eq := lazy_eq_eager p (code p.maxInput) (by intro i;change (List.ofFn i.2).length≤p.maxInput;rw [List.length_ofFn];exact Nat.le_of_lt_succ i.1.isLt)
    false (ProbOracleComp.simulate (call p.maxInput) P)
  rw [ProbOracleComp.runWith_simulate] at eq
  rw [←eq,project _ erase]
  symm;apply project
  intro q st
  by_cases ok : q.2.length≤p.maxInput
  · simp only [call,ok,dite_true,ProbOracleComp.runWith_query,code_key,tableH,ite_true,ROM.hash,PMF.map_comp]
    exact PMF.map_id _
  · simp [call,ok,tableH,ProbOracleComp.runWith_pure,StateT.pure]
end Foundations.OAEPBoundedEager
