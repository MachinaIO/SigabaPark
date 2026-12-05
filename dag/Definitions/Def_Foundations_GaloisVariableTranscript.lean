import Definitions.Def_Foundations_GaloisVariableRound
import Definitions.Def_Foundations_GaloisBlockIntegrity

/-! Adaptive real variable-IV GCM. Each next nonce, AD and payload may
depend on all prior transmitted ciphertexts and shortened tags. -/
namespace Foundations.GaloisVariableTranscript
open Cslib SigabaNeo Probability.PMF GaloisLengths GaloisPolynomial GaloisConcreteField
open GaloisHashedIV GaloisPrefixBound GaloisBlockQueries GaloisAdaptiveDomains
open GaloisPRFObserver (Program lift run observed)
abbrev History (t : ℕ) := List (NonceBytes × Input × BitString t)
abbrev Request (L : ℕ) := NonceBytes × {p : Packet // (p.val.ct.length+15)/16≤L}
abbrev Policy (t L : ℕ) := History t → ProbComp (Request L)
noncomputable def program {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L)
    (test : History t → ProbComp Bool) : ℕ → History t → Program Bool
  | 0,l => ProbOracleComp.sample (test l)
  | q+1,l => do
    let (v,p) ← ProbOracleComp.sample (ask l)
    let z ← lift (GaloisVariableRound.operation t u hw v p.val)
    program u hw ask test q ((v,z)::l)

noncomputable def transcript {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L)
    (test : History t → ProbComp Bool) (g : Bits → Bits) : ℕ → History t → PMF Bool
  | 0,l => ProbComp.eval (test l)
  | q+1,l => (ProbComp.eval (ask l)).bind fun (v,p) =>
    let h := bits.symm (g (fun _ => false))
    let z := GaloisVariableRound.answer t u hw h (initial h v) p.val (bits.symm ∘ g)
    transcript u hw ask test g q ((v,z)::l)

theorem faithful {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L)
    (test : History t → ProbComp Bool) (g : Bits → Bits) (q : ℕ) (l : History t) :
    (program u hw ask test q l).IsQueryBounded (q*(L+2)) ∧
      run g (program u hw ask test q l)=transcript u hw ask test g q l := by
  induction q generalizing l with
  | zero =>
    exact ⟨by simpa only [program,Nat.zero_mul] using (ProbOracleComp.IsQueryBounded.sample (spec:=fun _ : Bits => Bits) (test l)),by simp [program,run,ProbOracleComp.interpret_sample,transcript,ProbComp.eval]⟩
  | succ q ih =>
    constructor
    · simp only [program]
      conv_rhs => rw [← Nat.zero_add ((q+1)*(L+2))]
      apply OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _)
      rintro ⟨v,p⟩
      have h := ((GaloisVariableRound.round t u hw v p.val g).1.probOracleComp).bind (fun z => (ih ((v,z)::l)).1)
      apply h.mono
      rw [Nat.succ_mul]
      have := p.property
      omega
    · simp only [program,transcript,run,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,monad_bind_eq_bind]
      apply congrArg (PMF.bind _)
      funext request
      rcases request with ⟨v,p⟩
      change ((run g (lift _)).bind _) = _
      rw [GaloisPRFObserver.lift_law,(GaloisVariableRound.round t u hw v p.val g).2,PMF.pure_bind]
      exact (ih _).2

noncomputable def success {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L)
    (test : History t → ProbComp Bool) (q : ℕ) (D : PMF (Bits → Bits)) :=
  prob (D.bind fun g => transcript u hw ask test g q []) (·=true)

theorem switch {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L)
    (test : History t → ProbComp Bool) (q s k : ℕ) (I : Impl BlockCipher.sig) :
    let D := GaloisBlockIntegrity.keyed s k I
    let a := program u hw ask test q []
    let N := q*(L+2)
    a.IsQueryBounded N ∧
    |success u hw ask test q D-success u hw ask test q (uniformOfFintype (Bits → Bits))| ≤
    |observed D a-observed GaloisBlockIntegrity.permutations a| + (N.choose 2:ℝ)/2^128 := by
  intro D a N
  have eq (d : PMF (Bits → Bits)) : success u hw ask test q d = observed d a := by
    unfold success observed
    simp only [a,(faithful u hw ask test _ q []).2]
  have h := (faithful u hw ask test id q []).1
  refine ⟨h,?_⟩
  simp only [eq]
  exact (abs_sub_le _ (observed GaloisBlockIntegrity.permutations a) _).trans
    (add_le_add (le_refl _) (GaloisBlockIntegrity.switching a N h))
end Foundations.GaloisVariableTranscript
