import Definitions.Def_Foundations_GaloisSingleTable
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount

/-! A single PRF observer for adaptive GCM ciphertext integrity. Local coins
belong to the adversary. Each accepted encryption needs at most L+2 block
evaluations and the terminal tag check needs exactly two. -/
namespace Foundations.GaloisPRFObserver
open SigabaNeo Cslib GaloisPolynomial GaloisConcreteEncoding GaloisConcreteField
open GaloisCounter GaloisLengths GaloisNonceTranscript GaloisBlockQueries GaloisAdaptiveDomains
abbrev Program (α : Type) := ProbOracleComp (fun _ : Bits => Bits) α
abbrev Sized (L : ℕ) := {p : Packet // (p.val.ct.length+15)/16 ≤ L}
abbrev Ask (L : ℕ) := Log R → ProbComp (Nonce × Sized L)
abbrev Submit := Log R → ProbComp (Candidate R)

noncomputable def lift {α : Type} (p : Pgm α) : Program α :=
  OracleComp.interpret (fun x => ProbOracleComp.query x) p
noncomputable def run {α : Type} (g : Bits → Bits) (p : Program α) : PMF α :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun x => PMF.pure (g x))) p

theorem lift_law {α : Type} (g : Bits → Bits) (p : Pgm α) : run g (lift p)=PMF.pure (eval g p) := by
  induction p using PFunctor.FreeM.induction with
  | pure a => rfl
  | lift_bind q k ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    change run g (ProbOracleComp.query q >>= fun y => lift (k y))=_
    simp only [run,OracleComp.interpret_bind,ProbOracleComp.query,OracleComp.interpret_query,
      OracleComp.sumHandler,Sum.elim_inr,Probability.PMF.monad_bind_eq_bind,PMF.pure_bind]
    exact ih _

noncomputable def final (B : ℕ) (log : Log R) (z : Candidate R) : Pgm Bool :=
  collect bits.symm.toEquiv [reserved,mask z.1] (fun f => check B log z (auth block lengthBlock.toEmbedding f z.1 z.2.1)) (fun _ => 0)

theorem final_law (g : Bits → Bits) (B : ℕ) (log : Log R) (z : Candidate R) :
    eval g (final B log z)=check B log z (auth block lengthBlock.toEmbedding (GaloisSingleTable.typed g) z.1 z.2.1) := by
  simp [final,collect_eq,auth,install,GaloisSingleTable.typed,Function.comp_def]

noncomputable def observer {L : ℕ} (B : ℕ) (ask : Ask L) (submit : Submit) : ℕ → Log R → Program Bool
  | 0,log => do
    let z ← ProbOracleComp.sample (submit log)
    lift (final B log z)
  | q+1,log => do
    let z ← ProbOracleComp.sample (ask log)
    if (log.lookup z.1).isSome then observer B ask submit q log else do
      let (r,_) ← lift (operation block lengthBlock.toEmbedding bits.symm.toEquiv z.1 z.2.val.val)
      observer B ask submit q ((z.1,r)::log)

theorem calls {L : ℕ} (B Q : ℕ) (ask : Ask L) (submit : Submit) (log : Log R) :
    (observer B ask submit Q log).IsQueryBounded (Q*(L+2)+2) := by
  induction Q generalizing log with
  | zero =>
    simp only [observer,Nat.zero_mul,Nat.zero_add]
    refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) (m:=2) (fun z => ?_)
    exact (calls_le _ [reserved,mask z.1] _ _).probOracleComp
  | succ Q ih =>
    simp only [observer]
    conv_rhs => rw [← Nat.zero_add ((Q+1)*(L+2)+2)]
    refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) (m:=(Q+1)*(L+2)+2) (fun z => ?_)
    split
    · exact (ih log).mono (by simp [Nat.succ_mul])
    · have h := ((correct block lengthBlock.toEmbedding bits.symm.toEquiv z.1 z.2.val.val id).1.probOracleComp).bind
          (fun r => ih ((z.1,r.1)::log))
      apply h.mono
      have := z.2.property
      rw [Nat.succ_mul]
      omega

noncomputable def askLaw {L : ℕ} (ask : Ask L) : GaloisSingleTable.Ask := fun l =>
  (ProbComp.eval (ask l)).map fun z => (z.1,z.2.val)

theorem run_law {L : ℕ} (B Q : ℕ) (ask : Ask L) (submit : Submit) (log : Log R) (g : Bits → Bits) :
    run g (observer B ask submit Q log) =
    let f := GaloisSingleTable.typed g
    tablePlay GaloisNonceIntegrity.hash (f reserved) (fun n => f (mask n)) B
      (GaloisSingleTable.ciphertexts f (askLaw ask)) (fun l => ProbComp.eval (submit l)) Q log := by
  dsimp only
  induction Q generalizing log with
  | zero =>
    simp only [observer,run,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,Probability.PMF.monad_bind_eq_bind,tablePlay]
    rw [← PMF.bind_pure_comp]
    apply congrArg (PMF.bind _)
    funext z
    exact (lift_law g _).trans (congrArg PMF.pure (final_law g B log z))
  | succ q ih =>
    simp only [observer,run,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,Probability.PMF.monad_bind_eq_bind,
      tablePlay,GaloisSingleTable.ciphertexts,askLaw,PMF.bind_map,Function.comp_def]
    apply congrArg (PMF.bind _)
    funext z
    split
    · exact ih log
    · rw [OracleComp.interpret_bind,Probability.PMF.monad_bind_eq_bind]
      change ((run g (lift _)).bind _) = _
      rw [lift_law,(correct block lengthBlock.toEmbedding bits.symm.toEquiv z.1 z.2.val.val g).2,PMF.pure_bind]
      exact ih _

noncomputable def realGame {L : ℕ} (D : PMF (Bits → Bits)) (B Q : ℕ) (ask : Ask L) (submit : Submit) :=
  D.bind (fun g => GaloisSingleTable.play B Q (askLaw ask) (fun l => ProbComp.eval (submit l)) (GaloisSingleTable.typed g))
noncomputable def observed (D : PMF (Bits → Bits)) (a : Program Bool) := prob (D.bind (fun g => run g a)) (·=true)

theorem reduction {L : ℕ} (D : PMF (Bits → Bits)) (B Q : ℕ) (ask : Ask L) (submit : Submit) :
    let a := observer B ask submit Q []
    prob (realGame D B Q ask submit) (·=true) ≤
      |observed D a - observed (Probability.PMF.uniformOfFintype (PRF.Funs 128 128)) a| + ((B+1 : ℕ) : ℝ)/2^128 := by
  dsimp only
  have e (d : PMF (Bits → Bits)) : observed d (observer B ask submit Q []) =
      prob (realGame d B Q ask submit) (·=true) := by
    unfold observed realGame GaloisSingleTable.play
    simp only [run_law]
  have h := GaloisSingleTable.bound B Q (askLaw ask) (fun l => ProbComp.eval (submit l))
  rw [e,e]
  exact (sub_le_iff_le_add.mp (le_abs_self (_ - _))).trans (add_le_add_right h _)

end Foundations.GaloisPRFObserver
