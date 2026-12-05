import Definitions.Def_Foundations_DHROMDerivationMachine

/-! # Uniform costs for complete static and ephemeral KDF calls
Both bounds include DH arithmetic, framing, register rearrangement and the
terminal ROM channel. The polynomial precedes the field, clock and lengths. -/
namespace Foundations.DHROMDerivationCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ROM DLog GGMHM GlueP ElGamalM
open MerkleBounds DHROMPowerPacket DHROMDerivationMachine
structure Input where
  h : ROM.Params
  P : ZpParams
  p : KeyExchange.Params
  t : ℕ
  B : ℕ
def size (x : Input) := x.P.width+x.t+x.p.secBits+x.p.corrBits+(KeyExchange.paramsWord x.p).length+x.h.outLen+x.B
abbrev Cert := Poly size

theorem frontCost (pw : Word) (B : ℕ) : (front pw B).cost≤KM*(200*(B+pw.length+1))^2 := by
  apply (cost_parseM_le _ (flags ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [prep,pcount,pcount_putW,pcount_frmL];omega
theorem repackCost (B : ℕ) : (repack B).cost≤KM*(500*(B+1))^2 := by
  apply (cost_parseM_le _ (show (wrap B).LoopFree from ⟨lf_frmL ..,lf_frmL ..⟩) _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [wrap,pcount,pcount_frmL];omega
theorem uniform : ∃ K d : ℕ,∀ x : Input,
    (staticCall x.h x.P x.p x.t x.B).cost+(forwardCall x.h x.P x.p x.t x.B).cost≤K*(size x+1)^d := by
  change Cert _
  have p : Cert (fun x => (KeyExchange.paramsWord x.p).length) := linear (by intro x;unfold size;omega)
  have a : Cert (fun x => x.B) := linear (by intro x;unfold size;omega)
  have l : Cert (fun x => x.h.outLen) := linear (by intro x;unfold size;omega)
  have s : Cert (fun x => x.P.width+x.t+x.p.secBits+x.p.corrBits+1) := linear (by intro x;unfold size;omega)
  have g := ((const DHM.DHImpl.costC).mul (s.pow 4)).of_le (fun x =>
    (show ((DHM.DHImpl.impl x.P x.p x.t).machine KeyExchange.Alg.alice2).cost ≤ _ from by
      have h := DHM.DHImpl.cost_le (P:=x.P) x.p x.t;unfold KeyExchange.cost Machine.cost at *;omega))
  have m : Cert (fun x => (evaluator x.P x.p x.t).cost) := by
    apply Poly.of_le _ (fun x : Input => RevocationTree.Call.single_cost ((DHM.DHImpl.impl x.P x.p x.t).machine KeyExchange.Alg.alice2))
    unfold RevocationTree.Call.singleCost
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have mt := m.of_le (fun x => (evaluator x.P x.p x.t).time_le_cost)
  have stage (B : Input → ℕ) (cb : Cert B) (j : ℕ) : Cert (fun x => (DHROMPowerPacket.machine x.P x.p x.t (B x) j).cost) := by
    have D : Cert (fun x => bound x.P x.p x.t (B x)) := cb.add mt
    have f := ((const KM).mul (((const 200).mul ((cb.add p).add (const 1))).pow 2)).of_le (fun x => frontCost (KeyExchange.paramsWord x.p) (B x))
    have z := (((const 4).mul D).add (const 2))
    have k := (((const (KM+6*3^42*65*241)).mul ((((const 40).mul ((z.add D).add (const 1))).add
      ((const (j+1)).mul (((const 20).mul D).add (const 30)))).pow 2))).of_le
      (fun x => ThresholdSplice.insert_cost (4*bound x.P x.p x.t (B x)+2) (bound x.P x.p x.t (B x)) j)
    apply Poly.of_le _ (fun x : Input => Carry.cost_carry_le _ _ _ _)
    unfold Carry.carryFactor Carry.onFirstFactor
    repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have D : Cert (fun x => bound x.P x.p x.t x.B) := a.add mt
  have wrap := ((const KM).mul (((const 500).mul (D.add (const 1))).pow 2)).of_le (fun x => repackCost (bound x.P x.p x.t x.B))
  have nxt := stage _ (((const 24).mul D).add (const 24)) 1
  have fwd : Cert (fun x => (forward x.P x.p x.t x.B).cost) :=
    GenericThresholdSig.KeyGenTape.seqCost (stage _ a 5) (GenericThresholdSig.KeyGenTape.seqCost wrap nxt)
  have once (M : Input → Machine) (hm : Cert (fun x => (M x).cost)) : Cert (fun x => (DHROMHashCall.machine x.h (M x)).cost) := by
    have tm := hm.of_le (fun x => (M x).time_le_cost)
    exact ((l.add (const 29)).mul (((const 2).mul ((tm.add (const 2)).pow 2)).mul hm)).of_le (fun x => DHROMHashCall.cost x.h (M x))
  exact (once _ (stage _ a 2)).add (once _ fwd)
end Foundations.DHROMDerivationCost
