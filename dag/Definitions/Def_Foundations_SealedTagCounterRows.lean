import Definitions.Def_Foundations_SealedTagSwitch
import CslibFrontier.Probability.Uniform
import Definitions.Def_Foundations_PRFOutputBlocks
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution

/-! Expand each MAC-then-encrypt pad into the actual PRF counter blocks.
Encode a counter j of d bits after the IV and query the L legal indices. -/
namespace Foundations.SealedTagCounterRows
open Cslib SigabaNeo Probability.PMF SealedTagPRF PRFOutputBlocks

def address (v d L : ℕ) (hl : L≤2^d) (z : BitString v × Fin L) : BitString (v+d) :=
  (Fin.appendEquiv v d) (z.1,(BitString.equivFin d).symm (Fin.castLE hl z.2))

theorem inj (v d L : ℕ) (hl : L≤2^d) : Function.Injective (address v d L hl) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ e
  have eq := (Fin.appendEquiv v d (α:=Bool)).injective e
  obtain ⟨ab,ij⟩ := Prod.mk.inj eq
  exact Prod.ext ab (Fin.ext (congrArg (fun x : Fin (2^d) => x.val) ((BitString.equivFin d).symm.injective ij)))

def wide (v d L m : ℕ) (hl : L≤2^d) (f : PRF.Funs (v+d) m) : PRF.Funs v (L*m) :=
  fun iv => flattenEquiv L m (fun j => f (address v d L hl (iv,j)))

theorem random (v d L m : ℕ) (hl : L≤2^d) :
    (uniformOfFintype (PRF.Funs (v+d) m)).map (wide v d L m hl)=uniformOfFintype (PRF.Funs v (L*m)) := by
  let e := (Equiv.curry (BitString v) (Fin L) (BitString m)).trans
    (Equiv.piCongrRight fun _ => flattenEquiv L m)
  rw [← uniformOfFintype_map_equiv e,← uniformOfFintype_map_comp (R:=BitString m) (inj v d L hl),PMF.map_comp]
  rfl

noncomputable def collect {a m : ℕ} : (L : ℕ) → (Fin L → BitString a) → Target a m (Fin L → BitString m)
  | 0,_ => pure Fin.elim0
  | L+1,points => do
    let y ← ProbOracleComp.query (points 0)
    let ys ← collect L (fun j => points j.succ)
    return Fin.cons y ys

theorem collect_law {a m : ℕ} (f : PRF.Funs a m) (L : ℕ) (points : Fin L → BitString a) :
    run f (collect L points)=PMF.pure (fun j => f (points j)) := by
  induction L with
  | zero => apply congrArg PMF.pure;funext j;exact j.elim0
  | succ L ih =>
    simp only [collect,run,OracleComp.interpret_bind,ProbOracleComp.query,OracleComp.interpret_query,
      OracleComp.sumHandler,monad_bind_eq_bind,Sum.elim_inr,PMF.pure_bind,OracleComp.interpret_pure]
    change (run f (collect L _)).bind _ = _
    rw [ih,PMF.pure_bind]
    apply congrArg PMF.pure
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem collect_calls {a m : ℕ} (L : ℕ) (points : Fin L → BitString a) :
    (collect (m:=m) L points).IsQueryBounded L := by
  induction L with
  | zero => exact .pure _ _
  | succ L ih =>
    rw [collect]
    conv_rhs => rw [Nat.add_comm L 1]
    apply OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _)
    intro y
    exact OracleComp.IsCostBounded.bind (ih _) (m:=0) (fun _ => .pure _ _)

noncomputable def handler (v d L m : ℕ) (hl : L≤2^d) (iv : BitString v) : Target (v+d) m (BitString (L*m)) := do
  let ys ← collect L (fun j => address v d L hl (iv,j))
  return flattenEquiv L m ys

theorem handler_law (v d L m : ℕ) (hl : L≤2^d) (iv : BitString v) (f : PRF.Funs (v+d) m) :
    run f (handler v d L m hl iv)=PMF.pure (wide v d L m hl f iv) := by
  unfold handler
  simp only [run,OracleComp.interpret_bind,monad_bind_eq_bind]
  change (run f (collect L _)).bind _=_
  rw [collect_law,PMF.pure_bind]
  rfl

noncomputable def adapt {α : Type} (v d L m : ℕ) (hl : L≤2^d) (a : Target v (L*m) α) :=
  ProbOracleComp.simulate (handler v d L m hl) a

theorem law {α : Type} (v d L m : ℕ) (hl : L≤2^d) (a : Target v (L*m) α) (f : PRF.Funs (v+d) m) :
    run f (adapt v d L m hl a) = run (wide v d L m hl f) a := by
  unfold adapt run
  rw [ProbOracleComp.interpret_simulate]
  change OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun iv => run f (handler v d L m hl iv))) a = _
  simp only [handler_law]

theorem calls {α : Type} (v d L m : ℕ) (hl : L≤2^d) (a : Target v (L*m) α) (T : ℕ) (h : a.IsQueryBounded T) :
    (adapt v d L m hl a).IsQueryBounded (T*L) := by
  induction h with
  | pure => exact .pure _ _
  | liftBind u c n _ ih =>
    rcases u with j|x
    · change (ProbOracleComp.simulate _ (ProbOracleComp.sample (ProbComp.unifFin j) >>= c)).IsQueryBounded ((n+0)*L)
      rw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_sample]
      simpa only [adapt,Nat.zero_add,Nat.add_zero] using OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) ih
    · change (ProbOracleComp.simulate _ ((ProbOracleComp.query x : Target v (L*m) _) >>= c)).IsQueryBounded ((n+1)*L)
      rw [ProbOracleComp.simulate_bind,ProbOracleComp.simulate_query]
      have hh : (handler v d L m hl x).IsQueryBounded L :=
        OracleComp.IsCostBounded.bind (collect_calls L _) (m:=0) (fun _ => .pure _ _)
      simpa only [adapt,Nat.succ_mul,Nat.add_comm L (n*L)] using OracleComp.IsCostBounded.bind hh ih

theorem observer (v d L m : ℕ) (hl : L≤2^d) (r : Local v (L*m)) (A : Machine 1) (w : List Bool)
    (iv : View → BitString v) (test : View → BitString (L*m) → ProbComp Bool) :
    let a := adapt v d L m hl (terminal r A w iv test)
    a.IsQueryBounded ((A.time+1)*L) ∧
    (∀ f, run f a = play r A w iv test (wide v d L m hl f)) ∧
    (uniformOfFintype (PRF.Funs (v+d) m)).bind (fun f => run f a) =
      (uniformOfFintype (PRF.Funs v (L*m))).bind (play r A w iv test) := by
  intro a
  obtain ⟨hq,he⟩ := evaluation r A w iv test
  have eq (f : PRF.Funs (v+d) m) : run f a=play r A w iv test (wide v d L m hl f) := (law ..).trans (he _)
  refine ⟨calls _ _ _ _ _ _ _ hq,eq,?_⟩
  rw [← random v d L m hl,PMF.bind_map]
  exact congrArg _ (funext eq)

end Foundations.SealedTagCounterRows
