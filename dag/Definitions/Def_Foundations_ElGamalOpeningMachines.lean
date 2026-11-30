import Definitions.Def_Foundations_ElGamalStatementSigma
import Definitions.Def_Foundations_LinearSigma_Uniform

/-! # Encoded proofs of equal ElGamal plaintexts (Examples 20.1 and 20.2)

The statement contains the public keys and ciphertexts. In the first proof the
witness supplies both opening exponents. In the second it supplies their
difference under a common key. The generic five tape programs consume the
costed elementary operations for these specific maps. -/
namespace Foundations.ElGamalOpeningMachines
open SigabaNeo LinearSigma LinearSigma.Generic ElGamalStatementSigma
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
abbrev Triple (G : Type) := G × G × G
abbrev Pair (G : Type) := Triple G × Triple G

def coordinates : Vec q 2 →ₗ[ZMod q] ZMod q × ZMod q where
  toFun r := (r 0,r 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def equalModel (g : G) (xw : Vec q 2 ↪ Word) (vw : Triple G ↪ Word)
    (yw : Pair G ↪ Word) (desc : Word) : Model q (Vec q 2) (Triple G) (Pair G) where
  xword := xw
  vword := vw
  yword := yw
  desc := desc
  linear y := (equalMap g y).comp coordinates
  target := equalTarget

theorem equal_relation [DecidableEq G] (g : G) (xw vw yw desc) (r : Vec q 2) (y : Pair G) :
    (equalModel g xw vw yw desc).rel.rel r y ↔
      ∃ a, opens g (r 0) a y.1 ∧ opens g (r 1) a y.2 :=
  ElGamalStatementSigma.equal_relation g _ _

def singleCoordinate : Vec q 1 →ₗ[ZMod q] ZMod q where
  toFun r := r 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def differenceModel (g : G) (xw : Vec q 1 ↪ Word) (vw : (G × G) ↪ Word)
    (yw : Triple G ↪ Word) (desc : Word) : Model q (Vec q 1) (G × G) (Triple G) where
  xword := xw
  vword := vw
  yword := yw
  desc := desc
  linear y := ((LinearMap.toSpanSingleton (ZMod q) G g).prod
    (LinearMap.toSpanSingleton (ZMod q) G y.1)).comp singleCoordinate
  target := Prod.snd

theorem difference_relation (g : G) (xw vw yw desc) (r : Vec q 1) (u : G) (a b : G × G) :
    (differenceModel g xw vw yw desc).rel.rel r (rerand u a b) ↔
      r 0 • g = a.1-b.1 ∧ r 0 • u = a.2-b.2 := by
  change ((_,_) = (_, _)) ↔ _
  rw [Prod.mk.injEq]
  rfl

theorem compiled : ∃ C d : ℕ, ∀ {q n t : ℕ} [Fact q.Prime] {G Y : Type}
    [AddCommGroup G] [Module (ZMod q) G] [Nonempty Y] (M : Model q (Vec q n) G Y)
    (p : SigmaProtocol.Params) (K : Arithmetic M t p), 2^p.chalLen ≤ q →
    n*q*2^p.secBits ≤ 2^t →
    SigmaProtocol.cost (implementation K) ≤ C*(inputSize K+1)^d ∧
    SigmaProtocol.Correct M.rel p (implementation K) ∧
    SigmaProtocol.SpecialSound M.rel p (implementation K) ∧
    SigmaProtocol.SpecialSHVZK M.rel p (implementation K) := by
  obtain ⟨C,d,h⟩ := size_polynomial
  exact ⟨C,d, fun M p K hq ht => ⟨(cost_bound K).trans (h _), correct (laws K),
    sound (laws K) hq, statistical K ht⟩⟩

end Foundations.ElGamalOpeningMachines
