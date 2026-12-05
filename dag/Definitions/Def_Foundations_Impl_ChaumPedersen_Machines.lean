import Definitions.Def_Foundations_Impl_ChaumPedersen_Verify
import Definitions.Def_Foundations_Impl_ChaumPedersen_Scalar

/-! # Chaum–Pedersen as a clocked five-algorithm SigmaStat implementation -/
namespace Foundations.ChaumPedersen

open SigabaNeo DLog
variable (P : ZpParams) (p : SigmaProtocol.Params) (t : ℕ)

noncomputable def implementation : Impl SigmaProtocol.sig where
  machine := ![Commit.machine P p t, Scalar.resp P p, Verify.machineV P p, Scalar.ext P p, Sim.machineS P p t]
  deterministic a h := by
    fin_cases a
    · contradiction
    · contradiction
    · exact SchnorrM.deterministic_machB (Verify.shapeV P p) _
    · exact SchnorrM.deterministic_machB (Scalar.shapeExt P p) _
    · contradiction

/-- Decoding the two promised output frames commutes with the input sampler. -/
theorem decode_two {A : Type} (I : Impl SigmaProtocol.sig) (i : SigmaProtocol.Alg) (pw : List Bool)
    (xs : List (List Bool)) (μ : PMF A) (f g : A → List Bool)
    (hi : (SigmaProtocol.sig i).outputs.length = 2)
    (h : (I.machine i).run (encodeTuple (pw :: xs)) = μ.map fun a => encodeTuple [f a,g a]) :
    out2 I i pw xs = μ.map fun a => (f a,g a) := by
  simp only [out2,Impl.run,h,hi,PMF.map_comp]
  congr 1
  funext a
  simp only [Function.comp_apply]
  rw [show 2 = [f a,g a].length from rfl,decodeTuple_encodeTuple]
  rfl

open Classical in
theorem laws (hv : P.Valid) (hq : 2^p.chalLen ≤ P.q) : ProtocolLaws P hv p t (implementation P p t) := by
  haveI := Schnorr.fact_q hv
  constructor
  · intro x y
    apply decode_two _ _ _ _ _ _ _ rfl
    exact Commit.run_commit p t hv x y
  · intro x y r c hc
    apply DHM.DHImpl.out1_of_run _ _ _ _ _ rfl
    exact Scalar.run_resp p hv x r y c hc
  · intro y T c z hc
    have hr := Verify.run_verify P p hv y T c z hc
    have hvf := DHM.DHImpl.out1_of_run (implementation P p t) SigmaProtocol.Alg.verify
      (SigmaProtocol.paramsWord (rel P hv) p) [(model P hv).yword y,T,c,z]
      [decide (Verify.Acc P hv y T c z)] rfl hr
    rw [SigmaProtocol.Accepting,SigmaProtocol.verify,hvf,PMF.pure_apply,encBit]
    have e : Verify.Acc P hv y T c z ↔ ∃ b a, T = (model P hv).vword b ∧ z = (model P hv).xword a ∧
        (model P hv).linear y a = b + LinearSigma.challenge P.q c • (model P hv).target y := by
      constructor
      · rintro ⟨a,ht,hz⟩
        exact ⟨_,a,ht,hz,(sub_add_cancel _ _).symm⟩
      · rintro ⟨b,a,ht,hz,ha⟩
        refine ⟨a,?_,hz⟩
        simp [Verify.Tword,ha,ht]
    rw [← e]
    by_cases ha : Verify.Acc P hv y T c z <;> simp [ha]
  · intro y b a a' c c' hc hc' hne
    apply DHM.DHImpl.out1_of_run _ _ _ _ _ rfl
    exact Scalar.run_ext p hv hq a a' y b c c' hc hc' hne
  · intro y c hc
    apply decode_two _ _ _ _ _ _ _ rfl
    exact Sim.run_simulate p hv t y c hc

def costC : ℕ := 5*(8018*420^4+1038*3^42*120000^2)

theorem cost_bound (hv : P.Valid) :
    SigmaProtocol.cost (implementation P p t) ≤ costC * (P.width+t+p.secBits+p.chalLen+1)^4 := by
  let X := P.width+t+p.secBits+p.chalLen+1
  let K := 8018*420^4+1038*3^42*120000^2
  have sm : (P.width+p.secBits+p.chalLen+1)^4 ≤ X^4 := Nat.pow_le_pow_left (by dsimp [X]; omega) _
  have h₁ : (Commit.machine P p t).cost ≤ K*X^4 :=
    (Commit.cost_bound p t hv).trans (Nat.mul_le_mul_right _ (by decide))
  have h₂ : (Scalar.resp P p).cost ≤ K*X^4 := (Scalar.resp_cost P p hv).trans (Nat.mul_le_mul (by decide) sm)
  have h₃ : (Verify.machineV P p).cost ≤ K*X^4 := (Verify.cost_bound P p hv).trans (Nat.mul_le_mul_left _ sm)
  have h₄ : (Scalar.ext P p).cost ≤ K*X^4 := (Scalar.ext_cost P p hv).trans (Nat.mul_le_mul (by decide) sm)
  have h₅ : (Sim.machineS P p t).cost ≤ K*X^4 :=
    (Sim.cost_bound p hv t).trans (Nat.mul_le_mul_right _ (by decide))
  rw [SigmaProtocol.cost,Fin.sum_univ_five]
  change (Commit.machine P p t).cost + (Scalar.resp P p).cost + (Verify.machineV P p).cost +
    (Scalar.ext P p).cost + (Sim.machineS P p t).cost ≤ 5*K*X^4
  rw [mul_assoc]
  omega

end Foundations.ChaumPedersen
