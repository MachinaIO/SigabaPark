import Definitions.Def_Foundations_SigmaMachineRewind
import Definitions.Def_Foundations_OkamotoActive
import Definitions.Def_Foundations_OkamotoCollisionTape
import Definitions.Def_Foundations_Impl_Okamoto

/-! # Concurrent Okamoto probing and discrete-log inversion
The uniform challenge is represented internally by its exponent, as in
Okamoto.rel; the probing machine sees the relation header and public group
encoding. The collision stage consumes four encoded scalars and returns the
discrete logarithm on its output tape. -/
namespace Foundations.OkamotoProbeGame
open SigabaNeo Cslib OkamotoActive OkamotoCollisionTape LogFieldShift SigmaMachineRewind
open scoped ENNReal
variable (P : ZP) [Fact P.q.Prime] (v : P.Valid)
abbrev F := ZMod P.q
abbrev O := Option ((F P × F P) × (F P × F P))
noncomputable def probe (p : SigmaProtocol.Params) (J : F P → Impl SigmaProtocol.sig)
    (B : Machine 2) (w y : F P × F P) :=
  SigmaProtocol.wiOutput (Okamoto.rel P v y.1) p (J y.1) B w y.2
noncomputable def after (a b : F P) : O P → PMF (List Bool)
  | none => PMF.pure []
  | some (_,c,d) => (solve P v).M.run (encodeTuple [sc P a,sc P b,sc P c,sc P d])
variable {C : Type} [Fintype C] [Nonempty C] [DecidableEq C] (ι : C ↪ F P)
variable (A : Attack C (F P) (List Bool) P.q)
noncomputable def game (p : SigmaProtocol.Params) (J : F P → Impl SigmaProtocol.sig) (B : Machine 2) :=
  let U := Probability.PMF.uniformOfFintype (F P)
  U.bind fun h => U.bind fun b => U.bind fun a =>
    (recovered ι (1:F P) A (start 1 (probe P v p J B) h a b)).bind fun o =>
      (after P v a b o).map fun raw => decide (raw=encodeTuple [sc P h])

theorem dominates (p : SigmaProtocol.Params) (J : F P → Impl SigmaProtocol.sig) (B : Machine 2) :
    OkamotoActive.game ι (1:F P) A (probe P v p J B) true ≤ game P v ι A p J B true := by
  classical
  unfold OkamotoActive.game OkamotoActive.bases OkamotoActive.inverter game
  simp only [PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_apply]
  apply mono_bind
  intro h _
  simp only [smul_eq_mul,mul_one]
  apply mono_bind;intro b _
  apply mono_bind;intro a _
  rw [←PMF.bind_pure_comp]
  apply mono_bind;intro o _
  cases o with
  | none => simp [getLog,after]
  | some pair =>
    rcases pair with ⟨k,c,d⟩
    by_cases ne : b=d
    · simp [getLog,ne]
    · by_cases valid : c • (1:F P)+d • h=(pub 1 h a b).2
      · rw [after,solve_run P v a b c d ne,PMF.pure_map]
        have out : (a-c)/(d-b)=h := SigmaSelection.okamoto_collision (y:=a+b*h) rfl
          (by simpa [pub,smul_eq_mul] using valid) ne
        simp [getLog,ne,valid,out] <;> split <;> simp
      · have bad : ¬(c+d*h=(pub 1 h a b).2) := by simpa [smul_eq_mul] using valid
        simp [getLog,bad]

theorem security (p : SigmaProtocol.Params) (J : F P → Impl SigmaProtocol.sig) (B : Machine 2)
    (wi : ∀ h,SigmaProtocol.WitnessIndependent (Okamoto.rel P v h) p (J h)) :
    let g := (1:F P)
    let μ := (Probability.PMF.uniformOfFintype (F P)).bind (coins g (probe P v p J B))
    let ε := (Probability.Forking.accept μ (SigmaImpersonation.run (protocol ι g) A) true).toReal
    (ε^2-ε/Fintype.card C)*(1-1/(P.q:ℝ))≤(game P v ι A p J B true).toReal := by
  apply (honest_inversion ι (1:F P) A (probe P v p J B) (by intro a b eq;simpa [smul_eq_mul] using eq) ?_).trans
  · exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _)) (dominates P v ι A p J B)
  · intro w w' y hw hw'
    apply wi y.1 B y.2
    all_goals change _+y.1*_=y.2
    · simpa [protocol,smul_eq_mul,mul_comm] using hw
    · simpa [protocol,smul_eq_mul,mul_comm] using hw'
end Foundations.OkamotoProbeGame
