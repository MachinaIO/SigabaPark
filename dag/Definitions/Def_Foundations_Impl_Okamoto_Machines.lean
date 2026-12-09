import Definitions.Def_Foundations_Impl_Okamoto_ScalarLaws
import Definitions.Def_Foundations_Impl_ChaumPedersen_Machines

/-! # Okamoto as a clocked five-algorithm SigmaStat implementation
The machines depend on the public second-base word. Both commitment scalars
come from independent blocks of t fair coins.
-/
namespace Foundations.Okamoto
open SigabaNeo DLog
variable (P : ZpParams) (p : SigmaProtocol.Params) (t : ℕ)

noncomputable def implementation (H : List Bool) : Impl SigmaProtocol.sig where
  machine := ![Commit.machine P t H,Scalar.machineResp P p H,Verify.machineV P p H,
    Scalar.machineExt P p H,Sim.machineS P p H t]
  deterministic a ha := by
    fin_cases a
    · contradiction
    · contradiction
    · exact SchnorrM.deterministic_machB (Verify.shapeV P p H) _
    · exact SchnorrM.deterministic_machB (Scalar.shapeExt P p H) _
    · contradiction

open Classical in
theorem laws (hv : P.Valid) (h : ZMod P.q) (hq : 2^p.chalLen ≤ P.q) :
    ProtocolLaws P hv h p t (implementation P p t (P.elt h.val)) := by
  haveI := Schnorr.fact_q hv
  let H := P.elt h.val
  have ep : SigmaProtocol.paramsWord (rel P hv h) p = Sim.paramWord P p H := by
    change Sim.paramWord P p (LinearSigma.groupWord P hv h) = _
    rw [ChaumPedersen.Commit.group_eq]
  constructor
  · intro x y
    apply ChaumPedersen.decode_two _ _ _ _ _ _ _ rfl
    exact Commit.run_commit t hv h _
  · rintro ⟨a,b⟩ y ⟨u,v⟩ c hc
    apply DHM.DHImpl.out1_of_run _ _ _ _ _ rfl
    change (Scalar.machineResp P p H).run (encodeTuple [SigmaProtocol.paramsWord (rel P hv h) p,
      Scalar.pair P a b,LinearSigma.groupWord P hv y,Scalar.pair P u v,c]) =
      PMF.pure (encodeTuple [Scalar.pair P (u+LinearSigma.challenge P.q c*a) (v+LinearSigma.challenge P.q c*b)])
    rw [ep]
    simpa only [mul_comm] using Scalar.out_Resp P p hv hq H (LinearSigma.groupWord P hv y)
      (SchnorrM.SchnorrImpl.length_grp _) a b u v c hc
  · intro y T c z hc
    have hr := Verify.run_verify P p hv h y T c z hc
    have hvf := DHM.DHImpl.out1_of_run (implementation P p t H) SigmaProtocol.Alg.verify
      (SigmaProtocol.paramsWord (rel P hv h) p) [(model P hv h).yword y,T,c,z]
      [decide (Verify.Acc P hv h y T c z)] rfl hr
    rw [SigmaProtocol.Accepting,SigmaProtocol.verify,hvf,PMF.pure_apply,encBit]
    have et (a : ZMod P.q × ZMod P.q) : Verify.Tword P hv h y c a =
        (model P hv h).vword ((model P hv h).linear y a - LinearSigma.challenge P.q c • y) := by
      simp [Verify.Tword,model,smul_eq_mul,mul_comm]
    have e : Verify.Acc P hv h y T c z ↔ ∃ b a, T = (model P hv h).vword b ∧ z = (model P hv h).xword a ∧
        (model P hv h).linear y a = b + LinearSigma.challenge P.q c • (model P hv h).target y := by
      constructor
      · rintro ⟨a,ht,hz⟩
        rw [et] at ht
        exact ⟨_,a,ht,hz,(sub_add_cancel _ _).symm⟩
      · rintro ⟨b,a,ht,hz,ha⟩
        refine ⟨a,?_,hz⟩
        rw [et,ha]
        change T = (model P hv h).vword (b + LinearSigma.challenge P.q c • y - LinearSigma.challenge P.q c • y)
        simpa using ht
    rw [← e]
    by_cases ha : Verify.Acc P hv h y T c z <;> simp [ha]
  · rintro y g ⟨a,b⟩ ⟨u,v⟩ c d hc hd hn
    apply DHM.DHImpl.out1_of_run _ _ _ _ _ rfl
    change (Scalar.machineExt P p H).run (encodeTuple [SigmaProtocol.paramsWord (rel P hv h) p,
      LinearSigma.groupWord P hv y,LinearSigma.groupWord P hv g,c,Scalar.pair P a b,d,Scalar.pair P u v]) =
      PMF.pure (encodeTuple [Scalar.pair P ((LinearSigma.challenge P.q c-LinearSigma.challenge P.q d)⁻¹*(a-u))
      ((LinearSigma.challenge P.q c-LinearSigma.challenge P.q d)⁻¹*(b-v))])
    rw [ep]
    simpa only [mul_comm] using Scalar.out_Ext P p hv hq H (LinearSigma.groupWord P hv y)
      (SchnorrM.SchnorrImpl.length_grp _) a b u v c hc (LinearSigma.groupWord P hv g)
      d (SchnorrM.SchnorrImpl.length_grp _) hd hn
  · intro y c hc
    apply ChaumPedersen.decode_two _ _ _ _ _ _ _ rfl
    exact Sim.run_simulate p hv h y t c hc

def costC : ℕ := 5*(8018*480^4+1038*3^42*130000^2)
theorem cost_bound (hv : P.Valid) (H : List Bool) (hH : H.length = P.width) :
    SigmaProtocol.cost (implementation P p t H) ≤ costC * (P.width+t+p.secBits+p.chalLen+1)^4 := by
  let X := P.width+t+p.secBits+p.chalLen+1
  let K := 8018*480^4+1038*3^42*130000^2
  have sm : (P.width+p.secBits+p.chalLen+1)^4 ≤ X^4 := Nat.pow_le_pow_left (by dsimp [X]; omega) _
  have sc : (P.width+t+1)^4 ≤ X^4 := Nat.pow_le_pow_left (by dsimp [X]; omega) _
  have h₁ : (Commit.machine P t H).cost ≤ K*X^4 := (Commit.cost_bound t hv H hH).trans (Nat.mul_le_mul (by decide) sc)
  have h₂ : (Scalar.machineResp P p H).cost ≤ K*X^4 := (Scalar.cost_Resp P p hv H hH).trans (Nat.mul_le_mul_left _ sm)
  have h₃ : (Verify.machineV P p H).cost ≤ K*X^4 := (Verify.cost_bound P p hv H hH).trans (Nat.mul_le_mul (by decide) sm)
  have h₄ : (Scalar.machineExt P p H).cost ≤ K*X^4 := (Scalar.cost_Ext P p hv H hH).trans (Nat.mul_le_mul_left _ sm)
  have h₅ : (Sim.machineS P p H t).cost ≤ K*X^4 := (Sim.cost_bound p hv H t hH).trans (Nat.mul_le_mul_right _ (by decide))
  rw [SigmaProtocol.cost,Fin.sum_univ_five]
  change (Commit.machine P t H).cost + (Scalar.machineResp P p H).cost + (Verify.machineV P p H).cost +
    (Scalar.machineExt P p H).cost + (Sim.machineS P p H t).cost ≤ 5*K*X^4
  rw [mul_assoc]
  omega

end Foundations.Okamoto
