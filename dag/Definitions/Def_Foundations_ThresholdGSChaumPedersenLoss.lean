import Definitions.Def_Foundations_FiatShamirROMChaumPedersen
import Definitions.Def_Foundations_ThresholdGSProofNamespace

/-! # Concrete programming error for GS Chaum–Pedersen share proofs
For a ciphertext base g^b and secret share a, the witness proves equality
of discrete logarithms for (g^b,g^a,g^(ba)). Every proof programs the same
private share-proof table that answers the attacker's direct share-hash queries. -/
set_option maxRecDepth 8192
namespace Foundations.ThresholdGSChaumPedersenLoss
open SigabaNeo Cslib DLog ROM SigmaProtocol ChaumPedersen FiatShamirROMProgramming Probability
open FiatShamirROMChaumPedersen
open scoped ENNReal

def statement {q : ℕ} (b a : ZMod q) := (b,a,b*a)

theorem valid (P : ZpParams) (hv : P.Valid) (b a : ZMod P.q) :
    (rel P hv).rel a (statement b a) := by
  change (a,b*a)=(a,b*a)
  rfl

theorem one (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ)
    (hc : 2^p.chalLen≤P.q) (ht : P.q*2^p.secBits≤2^t) (b a : ZMod P.q) (s : ROM.State) :
    let y : (rel P hv).Y := statement b a
    let M := implementation P p t
    let label := (rel P hv).encY y
    CloseTo (real p M ⟨capacity P,p.chalLen⟩ a y s label) (simulated p M y s label)
      (s.table.length * atom P.q t + ((2:ℝ≥0∞)^p.secBits)⁻¹) := by
  intro y M label
  apply (programming_step p M (⟨capacity P,p.chalLen⟩ : ROM.Params) rfl _ (unpredictable P hv p t hc) a y (valid P hv b a) s label
    (fits P hv p t hc a y)).trans
  rw [programmed_transcript]
  apply CloseTo.bind_right
  intro c h
  apply CloseTo.map
  exact fun E => ((properties P hv p t M hc ht (laws P p t hv hc)).2.2.2 a y (valid P hv b a) c
    (BitString.length_of_mem_support_uniformList h) E).2

theorem transcript (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ)
    (hc : 2^p.chalLen≤P.q) (ht : P.q*2^p.secBits≤2^t) (A : Machine 2) (x : Word) (k : ℕ)
    (hk : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost) (A.machine.runOracle A.time x) k) :
    let R := rel P hv
    let M := implementation P p t
    let h : ROM.Params := ⟨capacity P,p.chalLen⟩
    CloseTo (A.runWith (handler R p M h false) x empty) (A.runWith (handler R p M h true) x empty)
      (k*(A.time*atom P.q t+((2:ℝ≥0∞)^p.secBits)⁻¹)) := by
  intro R M h
  apply transcript_error R p M h rfl _ (unpredictable P hv p t hc) _ _ _ A x A.time k
    (A.machine.query_bounds_runOracle A.time x).1 hk
  · intro a y xy c hlen E
    exact ((properties P hv p t M hc ht (laws P p t hv hc)).2.2.2 a y xy c hlen E).2
  · intro a y _ ts mem
    exact fits P hv p t hc a y ts mem

end Foundations.ThresholdGSChaumPedersenLoss
