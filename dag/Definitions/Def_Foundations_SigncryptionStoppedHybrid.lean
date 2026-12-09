import Definitions.Def_Foundations_SigncryptionIdentityCut
import Definitions.Def_Foundations_CramerShoup_Kit

/-! # Chosen-identity advantages averaged over reachable selection histories
A single key average is taken after each reachable stopped history. This
keeps the identity strings, random-oracle state and adversary continuation
correlated in both worlds. The integrity endpoint retains actual final
decryption. -/
namespace Foundations.SigncryptionStoppedHybrid
open SigabaNeo Cslib ROM Signcryption SigncryptionAdaptiveSelection SigncryptionIdentityCut

noncomputable def finish (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (r : Word × Joint) : PMF CIOutcome := do
  match r.2.1.ids with
  | none => return (r.1,r.2.1,[])
  | some (a,b) =>
    let m ← ROMSigncryption.decrypt h p i r.2.1.keyS.1 a r.2.1.keyR.2 b r.1 r.2.2
    return (r.1,r.2.1,m.1)

noncomputable def world {n : ℕ} (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (M : Machine) (channel : Fin n → Fin 5) (cca forward bit : Bool) (s : Stop n Word) :=
  (pairs (SigncryptionPreloadedGames.closedKeys p M)).bind fun keys =>
    resume forward keys (ProbOracleComp.runWith (ordinary h p i channel cca forward bit)) s

theorem integrity (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (M : Machine) (kg : i.machine Alg.keyGen=ReceiverDHReduction.machine M) (A : Machine 5) :
    ROMSigncryption.ciExp h p i A =
      (stop p ciChannel h (A.machine.runOracle A.time (paramsWord p)) empty).bind
        fun s => (world h p i M ciChannel false false false s).bind (finish h p i) := by
  change (ProbOracleComp.runWith (ordinary h p i ciChannel false false false)
    (A.machine.runOracle A.time (paramsWord p)) ({},empty)).bind (finish h p i)=_
  rw [keyExchange h p i M kg,PMF.bind_bind];rfl

theorem confidentiality (h : ROM.Params) (p : Signcryption.Params) (i : ROMSigncryption.Implementation)
    (M : Machine) (kg : i.machine Alg.keyGen=ReceiverDHReduction.machine M) (A : Machine 6) (forward : Bool)
    (E : Set (Word × Joint)) (ε : ℝ)
    (localBound : ∀ s∈(stop p id h (A.machine.runOracle A.time (paramsWord p)) empty).support,
      |((world h p i M id true forward true s).toOuterMeasure E).toReal -
        ((world h p i M id true forward false s).toOuterMeasure E).toReal|≤ε) :
    |((ROMSigncryption.ccaExp h p i forward true A).toOuterMeasure E).toReal -
      ((ROMSigncryption.ccaExp h p i forward false A).toOuterMeasure E).toReal|≤ε := by
  have game (b : Bool) : ROMSigncryption.ccaExp h p i forward b A =
      (stop p id h (A.machine.runOracle A.time (paramsWord p)) empty).bind (world h p i M id true forward b) :=
    keyExchange h p i M kg id true forward b _
  rw [game,game]
  exact CSKit.abs_outer_bind_sub_le _ _ _ _ localBound
end Foundations.SigncryptionStoppedHybrid
