import Definitions.Def_Foundations_SealedTagBirthday
import Definitions.Def_Foundations_OneAssociatedSemantic
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

/-! The real-to-random PRF hop for MAC-then-encrypt. Run the source machine
with its private coins, the local MAC machine, and an independent public IV on
each query. A terminal query can use any IV determined by the transcript. -/
namespace Foundations.SealedTagPRF
open Cslib SigabaNeo Probability.PMF SealedTagHybrid SealedTagBirthday

abbrev Source (α : Type) := ProbOracleComp (fun _ : Fin 1 × W => W) α
abbrev Target (v k : ℕ) (α : Type) := ProbOracleComp (fun _ : BitString v => BitString k) α
abbrev View := W × List Seen
abbrev Local (v k : ℕ) := Pair v k → Fin 1 × W → List Seen → ProbComp View

noncomputable def localSign (p : MAC.Params) (I : Impl MAC.sig) (key : W) (v k t j : ℕ) : Local v k :=
  fun z q s => if MAC.IsMsg p q.2 then do
    let a ← OneAssociatedSemantic.sign p I key q.2
    return record (decide (s.length=j)) q.2 (PRF.funWord z.1) a
      (OTP.xorWord (q.2++a) ((PRF.funWord z.2).take (q.2.length+t))) s
  else pure ([],s)

theorem signLaw (p : MAC.Params) (I : Impl MAC.sig) (key : W) (v k t j : ℕ) (z : Pair v k) (q : Fin 1 × W) (s : List Seen) :
    ProbComp.eval (localSign p I key v k t j z q s) = cipher p I key v k t j z q s := by
  unfold localSign cipher
  by_cases h : MAC.IsMsg p q.2 <;> simp [h,ProbComp.eval_bind,ProbComp.eval_pure,OneAssociatedSemantic.sign_eq,PMF.bind_pure_comp,Function.comp_def]

noncomputable def adapt {v k : ℕ} {α : Type} (r : Local v k) :
    Source α → List Seen → Target v k (α × List Seen)
  | .pure a,s => pure (a,s)
  | .liftBind (.inl n) c,s => .liftBind (.inl n) fun i => adapt r (c i) s
  | .liftBind (.inr q) c,s => do
    let x ← ProbOracleComp.sample (ProbComp.uniform (BitString v))
    let y ← ProbOracleComp.query x
    let a ← ProbOracleComp.sample (r (x,y) q s)
    adapt r (c a.1) a.2

noncomputable def run {v k : ℕ} {α : Type} (f : PRF.Funs v k) (a : Target v k α) :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun x => PMF.pure (f x))) a

theorem law {v k : ℕ} {α : Type} (r : Local v k) (f : PRF.Funs v k) (a : Source α) (s : List Seen) :
    run f (adapt r a s) = ProbOracleComp.runWith (fun q h =>
      (uniformOfFintype (BitString v)).bind (fun x => ProbComp.eval (r (x,f x) q h))) a s := by
  induction a using PFunctor.FreeM.induction generalizing s with
  | pure a => rfl
  | lift_bind u c ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    rcases u with n|q
    · rw [Split.runWith_liftBind_inl]
      change (ProbComp.unifOracle n).bind _ = _
      exact congrArg (PMF.bind _) (funext fun i => ih i s)
    · rw [Split.runWith_liftBind_inr]
      simp only [adapt,run,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,ProbComp.eval_uniform,
        ProbOracleComp.query,OracleComp.interpret_query,OracleComp.sumHandler,Sum.elim_inr,
        monad_bind_eq_bind,PMF.pure_bind,PMF.bind_bind]
      rw [show OracleComp.interpret ProbComp.unifOracle (ProbComp.uniform (BitString v)) = _ from ProbComp.eval_uniform (BitString v)]
      exact congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun (z : View) => ih z.1 z.2))

theorem calls {v k : ℕ} {α : Type} (r : Local v k) (a : Source α) (s : List Seen)
    (T : ℕ) (ht : a.IsQueryBounded T) : (adapt r a s).IsQueryBounded T := by
  induction a generalizing s T with
  | pure => exact .pure _ _
  | liftBind u c ih =>
    rw [ProbOracleComp.IsQueryBounded,OracleComp.IsCostBounded.liftBind_iff] at ht
    rcases u with n|q
    · exact OracleComp.IsCostBounded.liftBind_iff.mpr ⟨ht.1,fun i => ih i _ _ (ht.2 i)⟩
    · cases T with
      | zero => exact False.elim (by have h:=ht.1; change 1≤0 at h; omega)
      | succ T =>
        simp only [adapt]
        have hz {β γ : Type} (μ : ProbComp β) (c : β → Target v k γ) (n : ℕ)
            (h : ∀ z, (c z).IsQueryBounded n) : ((ProbOracleComp.sample μ >>= c) : Target v k γ).IsQueryBounded n := by
          simpa only [Nat.zero_add] using OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample μ) h
        apply hz
        intro x
        simpa only [Nat.one_add] using OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query x)
          (fun y => hz (r (x,y) q s) _ T (fun (z : View) => ih z.1 z.2 T (by simpa using ht.2 z.1)))

noncomputable def terminal {v k : ℕ} (r : Local v k) (A : Machine 1) (w : W)
    (iv : View → BitString v) (test : View → BitString k → ProbComp Bool) : Target v k Bool := do
  let z ← adapt r (A.machine.runOracle A.time w) []
  let y ← ProbOracleComp.query (iv z)
  ProbOracleComp.sample (test z y)

noncomputable def play {v k : ℕ} (r : Local v k) (A : Machine 1) (w : W)
    (iv : View → BitString v) (test : View → BitString k → ProbComp Bool) (f : PRF.Funs v k) :=
  (A.runWith (fun q h => (uniformOfFintype (BitString v)).bind
    fun x => ProbComp.eval (r (x,f x) q h)) w []).bind fun z => ProbComp.eval (test z (f (iv z)))

theorem evaluation {v k : ℕ} (r : Local v k) (A : Machine 1) (w : W)
    (iv : View → BitString v) (test : View → BitString k → ProbComp Bool) :
    (terminal r A w iv test).IsQueryBounded (A.time+1) ∧
    ∀ f, run f (terminal r A w iv test)=play r A w iv test f := by
  constructor
  · apply OracleComp.IsCostBounded.bind (calls r _ [] A.time (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1)
    intro z
    exact OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) (fun y => ProbOracleComp.IsQueryBounded.sample _)
  · intro f
    unfold terminal play
    simp only [run,OracleComp.interpret_bind,monad_bind_eq_bind]
    change (run f (adapt r _ [])).bind _ = _
    rw [law]
    apply congrArg (PMF.bind _)
    funext z
    simp [ProbOracleComp.query,OracleComp.interpret_query,OracleComp.sumHandler,OracleComp.interpret_bind,
      ProbOracleComp.interpret_sample,monad_bind_eq_bind]
    rfl

end Foundations.SealedTagPRF
