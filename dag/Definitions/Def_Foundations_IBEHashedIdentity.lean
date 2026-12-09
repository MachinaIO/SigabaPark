import Definitions.Def_Foundations_IBE
import Definitions.Def_Foundations_IBEIdentityCollisions
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
/-! # IBE with hashed identities (15.27)
Key extraction and challenge encryption use the same hash. A legal pair of
distinct external identities can therefore use the same underlying key.
The adaptive collision bound includes every identity hashed by the game. -/
namespace Foundations.IBEHashedIdentity
open SigabaNeo Cslib RandomOracle
open scoped ENNReal
abbrev W := List Bool
variable {I D : Type}
noncomputable def decryptLaw (p : IBE.Params) (impl : Impl IBE.sig) (encode : D → W)
    (h : I → D) (keys : W × W) (keyId challengeId : I) (m : W) :=
  (IBE.keyGen p impl keys.2 (encode (h keyId))).bind fun sk =>
    (IBE.enc p impl keys.1 (encode (h challengeId)) m).bind (IBE.dec p impl sk)
theorem collision_decrypts (p : IBE.Params) (impl : Impl IBE.sig) (hc : IBE.Correct p impl)
    (encode : D → W) (valid : ∀ d, IBE.IsId p (encode d)) (h : I → D)
    (keys : W × W) (hk : keys ∈ (IBE.setup p impl).support) (i j : I)
    (same : h i=h j) (m : W) (hm : IBE.IsMsg p m) :
    decryptLaw p impl encode h keys i j m m=1 := by
  unfold decryptLaw
  rw [same]
  exact hc keys hk _ m (valid _) hm
theorem selected (p : IBE.Params) (impl : Impl IBE.sig) (hc : IBE.Correct p impl)
    {t n : ℕ} (encode : Fin n → W) (valid : ∀ d, IBE.IsId p (encode d))
    (h : IBEIdentityCollisions.Table t n) (i j : Fin t) (hs : IBEIdentityCollisions.select h=some (i,j))
    (keys : W × W) (hk : keys ∈ (IBE.setup p impl).support) (m : W) (hm : IBE.IsMsg p m) :
    i≠j ∧ decryptLaw p impl encode h keys i j m m=1 := by
  obtain ⟨ne,eq⟩ := IBEIdentityCollisions.distinct_same h i j hs
  exact ⟨ne,collision_decrypts p impl hc encode valid h keys hk i j eq m hm⟩
structure History (I : Type) where
  keyed : List I
  challenge : Option I
def conflict (s : History I) (c : List (I × D)) := ∃ i ∈ s.keyed, ∃ j, s.challenge=some j ∧
  i ≠ j ∧ ∃ d,(i,d) ∈ c ∧ (j,d) ∈ c
theorem birthday [BEq I] [LawfulBEq I] [Fintype D] [Nonempty D]
    (program : ProbOracleComp (fun _ : I => D) (History I)) (q : ℕ) (hq : program.IsQueryBounded q) :
    (ProbOracleComp.runWith (memoize (fun _ : I => Probability.PMF.uniformOfFintype D)) program []).toOuterMeasure
      {x | conflict x.1 x.2} ≤ (q.choose 2 : ℝ≥0∞)/Fintype.card D := by
  apply le_trans _ (toOuterMeasure_hasOutputCollision_runWith_memoize_uniform_le hq)
  apply MeasureTheory.measure_mono
  rintro ⟨s,c⟩ ⟨i,_,j,_,ne,d,hi,hj⟩
  exact ⟨(i,d),hi,(j,d),hj,ne,rfl⟩
end Foundations.IBEHashedIdentity
