import Definitions.Def_Foundations_PreimageSigmaProtocol
import CslibFrontier.Crypto.Protocols.SigmaProtocol.Identification

/-! # Identification from explicit Sigma strategies

Boneh–Shoup v0.6, Theorems 19.3, 19.14, 19.15 and Examples 19.5–19.6.
The games sample private keys and full conversations. The direct impersonator generates the
eavesdropper's views from the public key, and the root finder rewinds its response state.
These are finite probability laws.
-/
namespace Foundations.SigmaIdentification
open Cslib Crypto Crypto.Protocols.SigmaProtocol SigmaCompose

variable {C X Y T Z : Type} (P : Protocol C X Y T Z)
open Classical in
noncomputable def asSigma : Crypto.Protocols.SigmaProtocol X Y T C Z where
  State := C → Z
  commit := P.prover
  respond _ _ s c := s c
  verify y t c z := decide (P.accept y t c z)

theorem accepts (y t c z) : (asSigma P).Accepts y t c z ↔ P.accept y t c z := by
  classical
  simp [asSigma,Crypto.Protocols.SigmaProtocol.Accepts]
theorem sound (h : P.Sound) : (asSigma P).SpecialSoundness P.rel P.extract :=
  fun y t c z d w hn ha hb => h y t c z d w hn ((accepts P ..).mp ha) ((accepts P ..).mp hb)
theorem zk (h : P.HVZK) : (asSigma P).SpecialHVZK P.rel P.sim :=
  ⟨fun y c a ha => (accepts P ..).mpr (h.1 y c a ha), h.2⟩

variable [Fintype C] [Nonempty C] (keys : PMF (X × Y))
theorem direct [∀ x y, Decidable (P.rel x y)] (h : P.Sound) (A : Impersonator Y T C Z) :
    (Game.succProbability ((asSigma P).directAttack keys A) : ℝ)^2 -
      Game.succProbability ((asSigma P).directAttack keys A) / Fintype.card C ≤
      Game.succProbability (oneWayGame keys P.rel (A.rewind P.extract)) :=
  sq_sub_le_oneWayGame_rewind ((sound P h).specialSoundOn keys) A

theorem eavesdrop (h : P.HVZK) (valid : ∀ k∈keys.support,P.rel k.1 k.2)
    (Q : ℕ) (A : Impersonator (Y × (Fin Q → T × C × Z)) T C Z) :
    (asSigma P).eavesdropAttack keys Q A = (asSigma P).directAttack keys (A.withSimulatedViews P.sim) :=
  eavesdropAttack_eq_directAttack (zk P h) valid A

noncomputable def gqKeys (n e : ℕ) [NeZero n] : PMF ((ZMod n)ˣ × (ZMod n)ˣ) :=
  (Probability.PMF.uniformOfFintype (ZMod n)ˣ).map fun x => (x,x^e)

noncomputable def rsaGame (n e : ℕ) [NeZero n] (B : (ZMod n)ˣ → PMF (ZMod n)ˣ) : Game :=
  (Probability.PMF.uniformOfFintype (ZMod n)ˣ).bind fun y => (B y).map fun x => decide (x^e=y)

theorem gq_inversion (n e : ℕ) [NeZero n] [NeZero e] (hp : e.Prime)
    (hco : (Nat.card (ZMod n)ˣ).Coprime e) (Q : ℕ)
    (A : Impersonator ((ZMod n)ˣ × (Fin Q → (ZMod n)ˣ × Fin e × (ZMod n)ˣ)) (ZMod n)ˣ (Fin e) (ZMod n)ˣ) :
    let P := PreimageSigma.gq n e
    let B := (A.withSimulatedViews P.sim).rewind P.extract
    (Game.succProbability ((asSigma P).eavesdropAttack (gqKeys n e) Q A) : ℝ) ≤
      1 / (e:ℝ) + Real.sqrt (Game.succProbability (rsaGame n e B)) := by
  let P := PreimageSigma.gq n e
  let B := (A.withSimulatedViews P.sim).rewind P.extract
  change _ ≤ 1/(e:ℝ)+Real.sqrt (Game.succProbability (rsaGame n e B))
  have L := PreimageSigma.gq_laws n e hp
  have valid : ∀ k∈(gqKeys n e).support,P.rel k.1 k.2 := by
    intro k hk
    obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
    rfl
  letI : ∀ x y, Decidable (P.rel x y) := fun x y => inferInstanceAs (Decidable (x^e=y))
  have hb := succProbability_eavesdropAttack_le (sound P L.2.1) (zk P L.2.2) valid A
  have heq : oneWayGame (gqKeys n e) P.rel B = rsaGame n e B := by
    simp only [oneWayGame,gqKeys,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,PMF.bind_map,Function.comp_def]
    unfold rsaGame
    conv_rhs => enter [1]; rw [← PreimageSigma.gq_public_key n e hco]
    rw [PMF.bind_map]
    congr 1
  rw [← heq]
  simpa only [Fintype.card_fin] using hb
end Foundations.SigmaIdentification
