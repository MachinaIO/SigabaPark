import Definitions.Def_Foundations_FSBatchStoppedDecrypt
import Definitions.Def_Foundations_FSDDHBits

/-! # Parallel-CCA batch error in the native signed ElGamal DDH advantage
The full real experiments are compared with the public saved-prefix games
before using the two native DDH tests. Each challenge bit incurs one replay
and fresh-acceptance loss. The remaining implementation interface identifies
the public transcript with the two-stage execution on the real DDH mask. -/
namespace Foundations.FSBatchDDHAdvantage
open SigabaNeo Cslib ROM SigmaProtocol DLog FiatShamirROMParallelCCA FSCCAPublicFinish
open FSBatchStoppedDecrypt FSDDHMachine FSDDHExperiment Cslib.Crypto.Game
open scoped ENNReal
variable (P : ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params) (I : ROMPKE.Implementation)
def bit (r : Word × Session) := decide (r.1=[true])
noncomputable def observed (A : Machine 3) (b : Bool) :=
  (game h pp I b A (fun _ => decrypt h pp I)).map bit
noncomputable def publicOutput (coins n : ℕ) (A : Machine 3) (b : Bool) :=
  ((FSCCAPublicFinish.draw h pp I b (FSElGamalResponse.select P) A n).bind
    (simulated h pp I b A (publicBatch P p h coins))).map bit
noncomputable def loss (A : Machine 3) (n : ℕ) : ℝ≥0∞ :=
  A.time*ENNReal.ofReal (1/(2:ℝ)^h.outLen+1/(n+1:ℝ))+A.time*(1/2^p.chalLen)
theorem advantage_bound (hv : P.Valid) (n coins z : ℕ) (cap : 2^p.chalLen≤P.q) (len : h.outLen=p.chalLen)
    (A : Machine 3) (M D : Machine) (msgs : Messages P)
    (stage : Ready P M msgs) (width : Fits P z msgs)
    (keygen : ∀ y∈(ROMPKE.keyGen h pp I empty).support,y.2.table=[])
    (laws : ∀ b,SchemeLaw P h pp I b n A)
    (executePublic : ∀ b,publicOutput P p h pp I coins n A b=FSElGamalDDH.real P msgs (next P D) b) :
    (advantage (observed h pp I A false) (observed h pp I A true) : ℝ≥0∞) ≤
      loss p h A n +
      (advantage (decision P z M D false P.desc.ddhReal) (decision P z M D false P.desc.ddhIdeal) : ℝ≥0∞) +
      (advantage (decision P z M D true P.desc.ddhIdeal) (decision P z M D true P.desc.ddhReal) : ℝ≥0∞) +
      loss p h A n := by
  let X := observed h pp I A
  let Y := publicOutput P p h pp I coins n A
  have hop (b) : (advantage (X b) (Y b) : ℝ≥0∞)≤loss p h A n :=
    coe_advantage_map_le_of_closeTo (coupled P p h pp I b hv n coins cap len A keygen (laws b)) bit
  have middle := FSDDHAdvantage.bound P z M D msgs hv stage width
  rw [←executePublic false,←executePublic true] at middle
  have a : (advantage (X false) (X true) : ℝ≥0∞)≤advantage (X false) (Y false)+advantage (Y false) (X true) :=
    by exact_mod_cast advantage_triangle (X false) (Y false) (X true)
  have b : (advantage (Y false) (X true) : ℝ≥0∞)≤advantage (Y false) (Y true)+advantage (Y true) (X true) :=
    by exact_mod_cast advantage_triangle (Y false) (Y true) (X true)
  have tail : (advantage (Y true) (X true) : ℝ≥0∞)≤loss p h A n := by
    rw [advantage_comm];exact hop true
  have mid : (advantage (Y false) (Y true) : ℝ≥0∞)≤
      (advantage (decision P z M D false P.desc.ddhReal) (decision P z M D false P.desc.ddhIdeal) : ℝ≥0∞)+
      (advantage (decision P z M D true P.desc.ddhIdeal) (decision P z M D true P.desc.ddhReal) : ℝ≥0∞) :=
    by exact_mod_cast middle
  exact a.trans ((add_le_add (hop false) (b.trans (add_le_add mid tail))).trans_eq (by ac_rfl))
theorem bits : ∃ K d : ℕ,∀ (P : ZpParams) (p : SigmaProtocol.Params) (h : ROM.Params) (pp : PKE.Params)
    (I : ROMPKE.Implementation) (n coins z k E : ℕ) (A : Machine 3) (M D : Machine) (msgs : Messages P),
    P.Valid → 2^p.chalLen≤P.q → h.outLen=p.chalLen → Ready P M msgs → Fits P z msgs → DLog.ddh.HardAt P k →
    (∀ y∈(ROMPKE.keyGen h pp I empty).support,y.2.table=[]) → (∀ b,SchemeLaw P h pp I b n A) →
    (∀ b,publicOutput P p h pp I coins n A b=FSElGamalDDH.real P msgs (next P D) b) →
    8*(2:ℝ)^k*(loss p h A n).toReal^2≤E →
    IndistBits k (8*(K*(P.width+z+M.cost+D.cost+1)^d)+E)
      ((observed h pp I A false) true).toReal ((observed h pp I A true) true).toReal := by
  obtain ⟨K,d,H⟩ := FSDDHBits.uniform
  refine ⟨K,d,?_⟩
  intro P p h pp I n coins z k E A M D msgs hv cap len ready width hard key laws executable charge
  let X b := ((observed h pp I A b) true).toReal
  let Y b := ((publicOutput P p h pp I coins n A b) true).toReal
  let ε := (loss p h A n).toReal
  have finite : loss p h A n≠⊤ := by unfold loss;finiteness
  have hop (b) : |X b-Y b|≤ε := by
    have le := coe_advantage_map_le_of_closeTo (coupled P p h pp I b hv n coins cap len A key (laws b)) bit
    have r := ENNReal.toReal_mono finite le
    change (advantage (observed h pp I A b) (publicOutput P p h pp I coins n A b) : ℝ)≤ε at r
    rw [coe_advantage,coe_succProbability,coe_succProbability] at r
    exact r
  have dist : |X false-X true|≤|Y false-Y true|+2*ε := by
    calc _ ≤ |X false-Y false|+|Y false-X true| := abs_sub_le .. 
         _ ≤ ε+(|Y false-Y true|+|Y true-X true|) := add_le_add (hop false) (abs_sub_le ..)
         _ ≤ _ := by rw [abs_sub_comm (Y true) (X true)];linarith [hop true]
  have step : (X false-X true)^2≤2*(Y false-Y true)^2+8*ε^2 := by
    have sq := pow_le_pow_left₀ (abs_nonneg _) dist 2
    nlinarith [sq_abs (X false-X true),sq_abs (Y false-Y true),sq_nonneg (|Y false-Y true|-2*ε)]
  have pub := H P z k M D msgs hv ready width hard
  rw [←executable false,←executable true] at pub
  let F := K*(P.width+z+M.cost+D.cost+1)^d
  change (2:ℝ)^k*(Y false-Y true)^2≤(4*F : ℕ) at pub
  change (2:ℝ)^k*(X false-X true)^2≤(8*F+E : ℕ)
  change 8*(2:ℝ)^k*ε^2≤E at charge
  push_cast at pub ⊢
  have scaled := mul_le_mul_of_nonneg_left step (show (0:ℝ)≤2^k by positivity)
  nlinarith
end Foundations.FSBatchDDHAdvantage
