import Definitions.Def_Foundations_ThresholdBLSTwistWire
import Definitions.Def_Foundations_ThresholdBLSShamir

/-! Exact ROM reductions for Games 22.1 and 22.8. Hash and signing ports share the
ordinary BLS table and all signing queries preserve its original quota. -/
namespace Foundations.ThresholdBLSSecurity
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSEmbedding ThresholdBLSOracle
variable (P : Certified.Params)
variable {R I M : Type} [AddCommGroup R] [Module (F P) R] [Fintype R] [Fintype M] [DecidableEq M]
variable (code : M ↪ W)
abbrev Client (P : Certified.Params) {I : Type} (J : Finset I) :=
  W → (I → W) → (J → F P) → ProbOracleComp Spec W

noncomputable def reduction (mat : I → ThresholdSpanSharing.Form (F P) R) (packet : (I → W) → W)
    (J : Finset I) (u : R) (A : Client P J) (pk : W) : ProbOracleComp Spec W := do
  let r ← ProbOracleComp.sample (ProbComp.uniform R)
  ProbOracleComp.simulate (translate P mat packet u r)
    (A pk (ThresholdBLSTwistWire.commit P mat pk u r) (fun j => offset P mat r j))

theorem fixed (mat : I → ThresholdSpanSharing.Form (F P) R) (packet : (I → W) → W) (J : Finset I)
    (u : R) (hz : ∀ j : J,slope P mat u j=0) (A : Client P J) (a : F P) (H : M → F P) (Q : ℕ) :
    ProbOracleComp.runWith (BLSForgery.handler P code Q (scalar P a) (scalar P ∘ H))
      (reduction P mat packet J u A (P.val.g2 a.val)) [] =
    (Probability.PMF.uniformOfFintype R).bind (fun r =>
      let sh := fun j => mat j (a,r)
      ProbOracleComp.runWith (real P code packet sh H Q)
        (A (P.val.g2 a.val) (fun i => P.val.g2 (sh i).val) (fun j => sh j)) []) := by
  unfold reduction
  rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,ProbComp.eval_uniform,PMF.bind_map]
  conv_rhs => rw [←joint P a u]
  apply Probability.PMF.bind_congr_on_support
  intro r _
  have pub := funext (ThresholdBLSTwistWire.law P mat u r a)
  have sec : (fun j : J => offset P mat r j)=(fun j : J => mat j (a,r+a • u)) :=
    funext (fun j => (corrupt P mat u r j a (hz j)).symm)
  dsimp only [Function.comp_apply]
  rw [pub,sec]
  exact adaptive P code mat packet u r a H Q _ []

def field (a : BLSGroupROM.Scalar P) : F P := a.val
theorem scalar_field (a : BLSGroupROM.Scalar P) : scalar P (field P a)=a := by
  apply Fin.ext;simp [ThresholdBLSLinear.scalar,field,ZMod.val_natCast_of_lt a.isLt]

noncomputable def ordinary (Q : ℕ) (B : W → ProbOracleComp Spec W) :=
  (BLSGroupROM.uniformScalar P).bind fun a => (Probability.PMF.pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind fun H =>
    (ProbOracleComp.runWith (BLSForgery.handler P code Q a H) (B (P.val.g2 a.val)) []).map fun z =>
      BLSForgery.finish P code a H z.1 z.2

noncomputable def game (mat : I → ThresholdSpanSharing.Form (F P) R) (packet : (I → W) → W)
    (J : Finset I) (A : Client P J) (Q : ℕ) :=
  (BLSGroupROM.uniformScalar P).bind fun a => (Probability.PMF.pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind fun H =>
    ((Probability.PMF.uniformOfFintype R).bind fun r =>
      let sh := fun i => mat i (field P a,r)
      ProbOracleComp.runWith (real P code packet sh (field P ∘ H) Q)
        (A (P.val.g2 a.val) (fun i => P.val.g2 (sh i).val) (fun j => sh j)) []).map fun z =>
          BLSForgery.finish P code a H z.1 z.2

theorem reduction_law (mat : I → ThresholdSpanSharing.Form (F P) R) (packet : (I → W) → W)
    (J : Finset I) (u : R) (hz : ∀ j : J, slope P mat u j=0) (A : Client P J) (Q : ℕ) :
    ordinary P code Q (reduction P mat packet J u A)=game P code mat packet J A Q := by
  unfold ordinary game
  congr 1
  funext a
  congr 1
  funext H
  congr 1
  have e := fixed P code mat packet J u hz A (field P a) (field P ∘ H) Q
  have v : (field P a).val=a.val := congrArg Fin.val (scalar_field P a)
  have f : ThresholdBLSLinear.scalar P ∘ (field P ∘ H)=H := funext (fun m => scalar_field P _)
  simpa only [scalar_field,v,f] using e

theorem span_security (mat : I → ThresholdSpanSharing.Form (F P) R) (packet : (I → W) → W)
    (J : Finset I) (unauthorized : ¬ThresholdSpanSharing.accepts mat J) (A : Client P J) :
    ∃ B : W → ProbOracleComp Spec W,∀ Q,ordinary P code Q B=game P code mat packet J A Q := by
  obtain ⟨u,hz⟩ := hidden P mat J unauthorized
  exact ⟨reduction P mat packet J u A,reduction_law P code mat packet J u hz A⟩

theorem threshold_security {N : ℕ} (p : Cslib.Crypto.Protocols.SecretSharing.Shamir.Params (F P) (Fin N))
    (J : Finset (Fin N)) (unauthorized : ¬Cslib.Crypto.Protocols.SecretSharing.Shamir.authorized p J) (A : Client P J) :
    ∃ B : W → ProbOracleComp Spec W,∀ Q,ordinary P code Q B=
      game P code (ThresholdBLSShamir.matrix P p) (fun ss => encodeTuple (List.ofFn ss)) J A Q :=
  span_security P code _ _ _ (ThresholdBLSShamir.unqualified P p J unauthorized) A

end Foundations.ThresholdBLSSecurity
