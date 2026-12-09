import Definitions.Def_Foundations_ThresholdBLSEmbedding
import Definitions.Def_Foundations_BLSForgery
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith

/-! Adaptive two-channel threshold signing and public hash transcript under a fixed basis change. -/
namespace Foundations.ThresholdBLSOracle
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSEmbedding
variable (P : Certified.Params)
variable {R I S M : Type} [AddCommGroup R] [Module (F P) R]
variable [Fintype R] [Fintype M] [DecidableEq M] (code : M ↪ W)

abbrev Spec := fun _ : Fin 2 × W => W
def ask (q : Fin 2 × W) := ProbOracleComp.query (spec:=Spec) q

noncomputable def real (packet : (I → W) → W) (a : I → F P) (H : M → F P) (Q : ℕ)
    (q : Fin 2 × W) (old : List M) : PMF (W × List M) :=
  match decodeBy code q.2 with
  | none => PMF.pure ([],old)
  | some m => if q.1=1 then PMF.pure (encode P (H m),old)
    else if old.length<Q then PMF.pure (packet (fun j => sign P (a j) (H m)),m::old)
    else PMF.pure ([],old)

def translate (mat : I → ThresholdSpanSharing.Form (F P) R) (packet : (I → W) → W) (u r : R)
    (q : Fin 2 × W) : ProbOracleComp Spec W := do
  if q.1=1 then ask q else
    let sig ← ask q
    if sig=[] then return []
    let hash ← ask (1,q.2)
    return packet (fun j => response P mat u r j hash sig)

theorem encoded_nonempty (a : F P) : encode P a≠[] := by
  unfold encode Pairing.Params.g1 DLog.ECParams.elt
  cases P.val.curve.smul a.val P.val.curve.gen <;> simp [DLog.ECParams.encPoint]

theorem request (mat : I → ThresholdSpanSharing.Form (F P) R) (packet : (I → W) → W) (u r : R) (a : F P)
    (H : M → F P) (Q : ℕ) (q : Fin 2 × W) (old : List M) :
    ProbOracleComp.runWith (BLSForgery.handler P code Q (scalar P a) (scalar P ∘ H))
      (translate P mat packet u r q) old = real P code packet (fun j => mat j (a,r+a • u)) H Q q old := by
  have sig (m : M) : P.val.g1 (a.val*(H m).val%P.val.q)=sign P a (H m) := by
    simp [sign,encode,ZMod.val_mul,mul_comm]
  have ne (m : M) : sign P a (H m)≠[] := encoded_nonempty P _
  by_cases ha : q.1=1
  · simp only [translate,ha,ite_true,ask,ProbOracleComp.runWith_query,real,BLSForgery.handler]
    cases decodeBy code q.2 <;> simp [ha,encode,ThresholdBLSLinear.scalar,Function.comp_def]
  · simp only [translate,ha,ite_false,ask,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
      real,BLSForgery.handler]
    cases hm : decodeBy code q.2 with
    | none => simp [hm,PMF.pure_bind,ProbOracleComp.runWith_pure]
    | some m =>
      by_cases cap : old.length<Q <;>
        simp [hm,ha,cap,PMF.pure_bind,ProbOracleComp.runWith_pure,ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query,BLSForgery.handler,ThresholdBLSLinear.scalar,Function.comp_def,sig,ne,show P.val.g1 (H m).val=encode P (H m) from rfl]
      simp only [response_law P mat u r _ a (H m)]

theorem adaptive {Y : Type} (mat : I → ThresholdSpanSharing.Form (F P) R) (packet : (I → W) → W) (u r : R) (a : F P)
    (H : M → F P) (Q : ℕ) (A : ProbOracleComp Spec Y) (old : List M) :
    ProbOracleComp.runWith (BLSForgery.handler P code Q (scalar P a) (scalar P ∘ H))
      (ProbOracleComp.simulate (translate P mat packet u r) A) old =
    ProbOracleComp.runWith (real P code packet (fun j => mat j (a,r+a • u)) H Q) A old := by
  rw [ProbOracleComp.runWith_simulate]
  congr 1
  funext q s
  exact request P code mat packet u r a H Q q s

end Foundations.ThresholdBLSOracle
