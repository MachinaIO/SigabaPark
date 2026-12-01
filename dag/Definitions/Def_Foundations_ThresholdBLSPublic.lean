import Definitions.Def_Foundations_ThresholdBLSOracle

/-! Public linear reconstruction and the complete adaptive threshold transcript in the source group. -/
namespace Foundations.ThresholdBLSPublic
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSEmbedding ThresholdBLSOracle
variable (P : Certified.Params)
variable {G R I M : Type} [CommGroup G] [AddCommGroup R] [Module (F P) R] [Fintype R]
variable [Fintype M] [DecidableEq M]

def publicKey (g : G) (a : F P) := g^a.val
def commitment (mat : I → ThresholdSpanSharing.Form (F P) R) (g pk : G) (u r : R) (i : I) :=
  pk^(slope P mat u i).val * g^(offset P mat r i).val

theorem commitment_law (mat : I → ThresholdSpanSharing.Form (F P) R) (g : G) (hg : g^P.val.q=1)
    (a : F P) (u r : R) (i : I) :
    commitment P mat g (publicKey P g a) u r i=publicKey P g (mat i (a,r+a • u)) := by
  have modq (n : ℕ) : g^(n%P.val.q)=g^n := by
    conv_rhs => rw [←Nat.mod_add_div n P.val.q,pow_add,pow_mul,hg,one_pow,mul_one]
  unfold commitment publicKey
  rw [row,←pow_mul,←pow_add,ZMod.val_add,ZMod.val_mul,modq]
  rw [pow_add,pow_add,modq]

noncomputable def reducer {Y : Type} (code : M ↪ W) (mat : I → ThresholdSpanSharing.Form (F P) R)
    (packet : (I → W) → W) (J : Finset I) (u : R) (g pk : G)
    (A : G → (I → G) → (J → F P) → ProbOracleComp Spec Y) : ProbOracleComp Spec Y := do
  let r ← ProbOracleComp.sample (ProbComp.uniform R)
  ProbOracleComp.simulate (translate P mat packet u r) (A pk (commitment P mat g pk u r) (fun j => offset P mat r j))

theorem experiment {Y : Type} (code : M ↪ W) (mat : I → ThresholdSpanSharing.Form (F P) R)
    (packet : (I → W) → W) (J : Finset I) (forbidden : ¬ThresholdSpanSharing.accepts mat J)
    (g : G) (hg : g^P.val.q=1) (A : G → (I → G) → (J → F P) → ProbOracleComp Spec Y) :
    ∃ u : R,∀ (a : F P) (H : M → F P) (Q : ℕ),
    ProbOracleComp.runWith (BLSForgery.handler P code Q (scalar P a) (scalar P ∘ H))
      (reducer P code mat packet J u g (publicKey P g a) A) [] =
    (Probability.PMF.uniformOfFintype R).bind (fun r =>
      ProbOracleComp.runWith (real P code packet (fun j => mat j (a,r)) H Q)
        (A (publicKey P g a) (fun i => publicKey P g (mat i (a,r))) (fun j => mat j (a,r))) []) := by
  obtain ⟨u,hu⟩ := hidden P mat J forbidden
  refine ⟨u,?_⟩
  intro a H Q
  unfold reducer
  rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,ProbComp.eval_uniform,PMF.bind_map]
  conv_rhs => rw [←joint P a u]
  apply Probability.PMF.bind_congr_on_support
  intro r _
  have pubs := funext (commitment_law P mat g hg a u r)
  have sec : (fun j : J => offset P mat r j)=(fun j : J => mat j (a,r+a • u)) :=
    funext (fun j => (corrupt P mat u r j a (hu j)).symm)
  dsimp only [Function.comp_apply]
  rw [pubs,sec]
  exact adaptive P code mat packet u r a H Q _ []

end Foundations.ThresholdBLSPublic
