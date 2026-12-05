import Definitions.Def_Foundations_BonehBoyenKDFTicket

/-! # Selective KDF tickets on the setup-dependent header domain
The native KDF primitive accepts arbitrary finite public domains. Conditioning
that domain on the setup slope gives an exact element-only embedding, with no
rejection or pairing. Security on each such domain is an additional assumption
when the installed KDF uses both coordinates. The evaluator's parameter word
does not encode either domain, so this changes no encryption algorithm.
-/
set_option maxHeartbeats 1600000
namespace Foundations.BonehBoyen.GraphKDF
open SigabaNeo Cslib Pairing PuncturedPoints
open RSAHashStages RSAHashWires ShamirRoot

def header (P : CP) (κ r : F P) := SelectiveKDF.X P (r,κ*r)
def params (P : CP) (H k : ℕ) (κ : F P) : KDF.Params :=
  { SelectiveKDF.params P H k with
    xSet:=Finset.univ.image (header P κ)
    xSet_nonempty:=Finset.univ_nonempty.image _ }

theorem challenge (P : CP) (H k : ℕ) (κ : F P) (I : Impl KDF.sig) (b : Bool) :
    KDF.challenge (params P H k κ) I b =
      (Probability.PMF.uniformOfFintype (F P)).bind fun r =>
        (SelectiveKDF.keyLaw P H k I b r (κ*r)).map fun z =>
          encodeTuple [KDF.paramsWord (SelectiveKDF.params P H k),header P κ r,z] := by
  have inj : Function.Injective (header P κ) := fun _ _ h => congrArg Prod.fst (KDFGate.public_injective P h)
  have hx : KDF.uniformX (params P H k κ)=(Probability.PMF.uniformOfFintype (F P)).map (header P κ) :=
    ElGamal.uniformOfFinset_image _ inj _
  have hy : KDF.uniformY (params P H k κ)=(Probability.PMF.uniformOfFintype (F P)).map (SelectiveKDF.Y P) :=
    ElGamal.uniformOfFinset_image _ (KDFGate.target_injective P) _
  simp only [KDF.challenge,hx,hy,PMF.bind_map,SelectiveKDF.keyLaw,PMF.map_bind]
  rfl

theorem adaptive (P : CP) (H k : ℕ) (κ : F P) (p : IBE.Params) (C : Selective.Components)
    (fake bit : Bool) (decode : Word → Option (F P)) (A : Machine 3) :
    let client := SelectiveKDF.client P p C decode κ bit A
    (KDF.challenge (params P H k κ) C.kdf fake).bind
      (SelectiveKDF.onTicket (fun _ _ => PMF.pure true) client) =
      (SelectiveKDF.matched P H k C.kdf fake κ client).map some := by
  dsimp only
  rw [challenge]
  simp only [SelectiveKDF.matched,PMF.bind_bind,PMF.bind_map,PMF.map_bind,Function.comp_def,
    header,SelectiveKDF.X,SelectiveKDF.parsed,PMF.pure_bind,ite_true]

/-- The raw native tickets already have the required layout. Every clocked
consumer gets exactly the original KDF bit bound with its own machine cost. -/
theorem bits (P : CP) (H k : ℕ) (κ : F P) (I : Impl KDF.sig)
    (secure : KDF.SecureKDF (params P H k κ) I) (A : Machine) :
    let D := fun b => (Probability.PMF.uniformOfFintype (F P)).bind fun r =>
      (SelectiveKDF.keyLaw P H k I b r (κ*r)).map fun z =>
        encodeTuple [KDF.paramsWord (SelectiveKDF.params P H k),header P κ r,z]
    IndistBits H A.cost (A.acceptProb (D false)) (A.acceptProb (D true)) := by
  dsimp only
  rw [←challenge,←challenge]
  have law (b : Bool) : KDF.kdfProb (params P H k κ) I b A =
      A.acceptProb (KDF.challenge (params P H k κ) I b) := by
    unfold KDF.kdfProb prob Machine.acceptProb
    rw [←PMF.toOuterMeasure_apply_singleton];rfl
  rw [←law,←law]
  exact secure A
end Foundations.BonehBoyen.GraphKDF
