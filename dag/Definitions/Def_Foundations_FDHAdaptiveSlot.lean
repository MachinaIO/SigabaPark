import Definitions.Def_Foundations_FDHSignatureExperiment

/-! # Planting an independent challenge at an adaptive ROM query slot
The index counts hash submissions in order, including repeats and invalid
requests. The separate fair-coin instructions do not consume slots. The
coupling covers arbitrary continuations and the entire final hash state. -/
namespace Foundations.FDHAdaptiveSlot
open SigabaNeo Cslib ROM FDHWholeOracle

def supply (h : ROM.Params) (q : Bool × Word) (s : State) (y : Word) : Word × State :=
  let t := record q.1 s q.2
  if q.2.length≤h.maxInput then
    match s.table.lookup q.2 with
    | some z => (z,t)
    | none => (y,program t q.2 y)
  else ([],t)

theorem sampled (h : ROM.Params) (q : Bool × Word) (s : State) :
    (uniformWord h.outLen).map (supply h q s)=host h q s := by
  change (uniformWord h.outLen).map (fun y => supply h q s y)=_
  by_cases valid : q.2.length≤h.maxInput
  · cases e : s.table.lookup q.2 with
    | none => simp [supply,valid,e,host,hash_fresh h q.1 q.2 s valid e]
    | some z =>
      rw [host,hash_hit _ _ _ _ _ valid e]
      simp only [supply,if_pos valid,e]
      exact PMF.map_const ..
  · simp only [supply,if_neg valid,host,ROM.hash,valid,ite_false]
    exact PMF.map_const ..

noncomputable def run {α : Type} (h : ROM.Params) (y : Word) :
    Client α → ℕ → State → PMF (α × State)
  | .pure z,_,s => PMF.pure (z,s)
  | .liftBind (.inl n) k,j,s =>
    (ProbComp.unifOracle n).bind fun b => run h y (k b) j s
  | .liftBind (.inr q) k,0,s =>
    let z := supply h q s y
    ProbOracleComp.runWith (host h) (k z.1) z.2
  | .liftBind (.inr q) k,j+1,s =>
    (host h q s).bind fun z => run h y (k z.1) j z.2

theorem exchange {α : Type} (h : ROM.Params) (C : Client α) (j : ℕ) (s : State) :
    (uniformWord h.outLen).bind (fun y => run h y C j s)=ProbOracleComp.runWith (host h) C s := by
  induction C generalizing j s with
  | pure z => simp [run,ProbOracleComp.runWith_pure]
  | liftBind q k ih =>
    cases q with
    | inl n =>
      simp only [run]
      rw [PMF.bind_comm]
      simp_rw [ih]
      change _ = ((ProbComp.unifOracle n).map (fun b => (b,s))).bind _
      rw [PMF.bind_map]
      rfl
    | inr q =>
      cases j with
      | zero =>
        simp only [run]
        change _ = (host h q s).bind _
        rw [←sampled,PMF.bind_map]
        rfl
      | succ j =>
        simp only [run]
        rw [PMF.bind_comm]
        exact congrArg _ (funext fun z => ih z.1 j z.2)

theorem signature (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (lim : Option ℕ) (A : Machine 2) (j : ℕ) :
    ((uniformWord h.outLen).bind (fun y => run h y (FDHSignatureExperiment.game i p lim A) j empty)).map Prod.fst =
      ROMSignature.forgeExp h p i lim A := by
  rw [exchange,FDHWholeOracle.exchange,FDHSignatureExperiment.exactGame]
end Foundations.FDHAdaptiveSlot
