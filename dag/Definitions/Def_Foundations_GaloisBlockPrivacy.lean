import Definitions.Def_Foundations_GaloisBlockIntegrity
import Definitions.Def_Foundations_GaloisTablePrivacy

/-! Real-versus-real chosen-plaintext privacy for full-tag GCM under a block
cipher, in the fixed 96-bit nonce branch. Both real observers are explicit
bounded-query programs, and submit reads the whole ciphertext/tag transcript. -/
namespace Foundations.GaloisBlockPrivacy
open Cslib SigabaNeo Probability.PMF GaloisLengths GaloisPolynomial GaloisConcreteEncoding GaloisConcreteField
open GaloisNonceTranscript GaloisBlockQueries GaloisTablePrivacy
open GaloisPRFObserver (Program lift run observed)
abbrev Sized (L : ℕ) := {z : Challenge // (z.left.val.ct.length+15)/16 ≤ L}
abbrev Ask (L : ℕ) := Log R → ProbComp (Sized L)
abbrev Test := Log R → ProbComp Bool
noncomputable def askLaw {L : ℕ} (ask : Ask L) : GaloisTablePrivacy.Ask := fun l => (ProbComp.eval (ask l)).map Subtype.val
noncomputable def observer {L : ℕ} (ask : Ask L) (test : Test) (b : Bool) : ℕ → Log R → Program Bool
  | 0,l => ProbOracleComp.sample (test l)
  | q+1,l => do
    let z ← ProbOracleComp.sample (ask l)
    if (l.lookup z.val.nonce).isSome then observer ask test b q l else do
      let (c,_) ← lift (operation block lengthBlock.toEmbedding bits.symm.toEquiv z.val.nonce (choose b z.val).val)
      observer ask test b q ((z.val.nonce,c)::l)

theorem calls {L : ℕ} (ask : Ask L) (test : Test) (b : Bool) (q : ℕ) (l : Log R) :
    (observer ask test b q l).IsQueryBounded (q*(L+2)) := by
  induction q generalizing l with
  | zero => simpa only [observer,Nat.zero_mul] using (ProbOracleComp.IsQueryBounded.sample (spec:=fun _ : Bits => Bits) (test l))
  | succ q ih =>
    simp only [observer]
    conv_rhs => rw [← Nat.zero_add ((q+1)*(L+2))]
    apply OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _)
    intro z
    split
    · exact (ih l).mono (by simp [Nat.succ_mul])
    · have he := ((correct block lengthBlock.toEmbedding bits.symm.toEquiv z.val.nonce (choose b z.val).val id).1.probOracleComp).bind
          (fun t => ih ((z.val.nonce,t.1)::l))
      apply he.mono
      have h : (choose b z.val).val.ct.length=z.val.left.val.ct.length := by cases b <;> simp [choose,z.val.size]
      rw [h,Nat.succ_mul]
      have := z.property
      omega

theorem run_law {L : ℕ} (ask : Ask L) (test : Test) (b : Bool) (q : ℕ) (l : Log R) (g : Bits → Bits) :
    run g (observer ask test b q l) =
      (GaloisTablePrivacy.transcript (fun n p => GaloisCounter.encrypt block lengthBlock.toEmbedding (GaloisSingleTable.typed g) n p.val)
        (askLaw ask) b q l).bind (fun z => ProbComp.eval (test z)) := by
  induction q generalizing l with
  | zero =>
    simp only [observer,run,ProbOracleComp.interpret_sample,GaloisTablePrivacy.transcript,PMF.pure_bind]
    rfl
  | succ q ih =>
    simp only [observer,run,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,monad_bind_eq_bind,
      GaloisTablePrivacy.transcript,askLaw,PMF.bind_map,PMF.bind_bind,Function.comp_def]
    apply congrArg (PMF.bind _)
    funext z
    split
    · exact ih l
    · rw [OracleComp.interpret_bind,monad_bind_eq_bind]
      change ((run g (lift _)).bind _) = _
      rw [GaloisPRFObserver.lift_law,(correct block lengthBlock.toEmbedding bits.symm.toEquiv z.val.nonce (choose b z.val).val g).2,
        PMF.pure_bind]
      exact ih _

noncomputable def success {L : ℕ} (D : PMF (Bits → Bits)) (ask : Ask L) (test : Test) (b : Bool) (Q : ℕ) :=
  prob ((D.bind (play b Q (askLaw ask))).bind (fun z => ProbComp.eval (test z))) (·=true)

theorem experiment {L : ℕ} (D : PMF (Bits → Bits)) (ask : Ask L) (test : Test) (b : Bool) (Q : ℕ) :
    success D ask test b Q = observed D (observer ask test b Q []) := by
  unfold success observed
  simp only [run_law,play,PMF.bind_bind]

private theorem four (x y z w e f g : ℝ) (a : |x-y|≤e) (b : |y-z|≤f) (c : |z-w|≤g) :
    |x-w|≤e+f+g := by
  have h := abs_sub_le x y w
  have h' := abs_sub_le y z w
  linarith

theorem privacy (s k : ℕ) (I : Impl BlockCipher.sig) {L : ℕ} (ask : Ask L) (test : Test) (Q : ℕ) :
    let D := GaloisBlockIntegrity.keyed s k I
    let a := fun b => observer ask test b Q []
    let N := Q*(L+2)
    (∀ b, (a b).IsQueryBounded N) ∧
    |success D ask test true Q-success D ask test false Q| ≤
      |observed D (a true)-observed GaloisBlockIntegrity.permutations (a true)| +
      2*((N.choose 2 : ℝ)/2^128) +
      |observed D (a false)-observed GaloisBlockIntegrity.permutations (a false)| := by
  intro D a N
  have quota (b : Bool) : (a b).IsQueryBounded N := calls ask test b Q []
  refine ⟨quota,?_⟩
  let U := uniformOfFintype (PRF.Funs 128 128)
  have eq : observed U (a true)=observed U (a false) := by
    change observed U (observer ask test true Q [])=observed U (observer ask test false Q [])
    rw [← experiment,← experiment]
    unfold success U
    rw [ideal,ideal]
  have h (b : Bool) := GaloisBlockIntegrity.switching (a b) N (quota b)
  have mid : |observed GaloisBlockIntegrity.permutations (a true)-observed GaloisBlockIntegrity.permutations (a false)| ≤
      2*((N.choose 2 : ℝ)/2^128) := by
    have z := abs_sub_le (observed GaloisBlockIntegrity.permutations (a true)) (observed U (a true)) (observed GaloisBlockIntegrity.permutations (a false))
    have ha := h true
    have hb := h false
    change |_-observed U (a true)| ≤ _ at ha
    change |_-observed U (a false)| ≤ _ at hb
    rw [eq] at z ha
    rw [abs_sub_comm] at hb
    linarith
  rw [experiment,experiment]
  exact four _ _ _ _ _ _ _ le_rfl mid (le_of_eq (abs_sub_comm ..))

end Foundations.GaloisBlockPrivacy
