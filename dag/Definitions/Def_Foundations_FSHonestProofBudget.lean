import Definitions.Def_Foundations_FSHonestProofPort

/-! Uniform bound for the compiled honest prover, including the actual
commitment and response implementations, parsing, the ROM call and forwarding. -/
namespace Foundations.FSHonestProofBudget
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM FSHonestProofPort FSProverRoutes SigmaProtocol
open MerkleBounds ElGamalM GlueP GGMHM
structure Input where
  I : SigabaNeo.Impl SigmaProtocol.sig
  n : ℕ
def size (i : Input) := i.n+(i.I.machine Alg.commit).cost+(i.I.machine Alg.respond).cost
abbrev B := Poly size
noncomputable abbrev preM (i : Input) := FSHonestProofPort.pre (i.I.machine Alg.commit) (FSHonestProofPort.room i.n)
noncomputable abbrev P (i : Input) := OPRFOneMorePairResult.machine (preM i)
noncomputable abbrev Q (i : Input) := FSHonestProofPort.post (i.I.machine Alg.respond) (FSHonestProofPort.room i.n)

private theorem time {M : Input → Machine} (mc : B fun i => (M i).cost) : B fun i => (M i).time :=
  mc.of_le fun i => (M i).time_le_cost
private theorem follow {M L : Input → Machine} (m : B fun i => (M i).cost) (l : B fun i => (L i).cost) :
    B fun i => ((M i).andThenLin (L i)).cost :=
  (((MerkleBounds.const 500000).mul m).mul l).of_le fun _ => Machine.cost_andThenLin_le_mul ..
private theorem hold {M : Input → Machine} {F : Input → ℕ} (m : B fun i => (M i).cost) (n : B F) :
    B fun i => (Carry.onFirst (M i) (F i)).cost :=
  ((((MerkleBounds.const 4).mul n).add (MerkleBounds.const 15921400)).mul m).of_le fun _ => Carry.cost_onFirst_le ..
private theorem clean {F : Input → ℕ} (n : B F) : B fun i => (OPRFOneMorePairResult.clean (F i)).cost := by
  have h (v : ℕ) : (OPRFOneMorePairResult.clean v).cost≤(KM+6*3^42*65*241)*(100*(v+1))^2 := by
    apply (cost_boundedM_le _ (OPRFOneMorePairResult.flags v).1 v).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [OPRFOneMorePairResult.body,pcount,EtMM.pcount_pairP,pcount_putW,encodeTuple_cons,encodeTuple_nil];omega
  exact ((MerkleBounds.const _).mul (((MerkleBounds.const 100).mul (n.add (MerkleBounds.const 1))).pow 2)).of_le fun i => h _
private theorem normalized {M : Input → Machine} (m : B fun i => (M i).cost) :
    B fun i => (OPRFOneMorePairResult.machine (M i)).cost := follow m (clean (time m))

private theorem range_sum (n : ℕ) : ((List.range n).map (·+11)).sum≤n*(n+11) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    nlinarith

local macro "prices" : tactic => `(tactic| repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.mul | with_reducible apply Poly.add)

theorem uniform : ∃ K d : ℕ,∀ i : FSHonestProofBudget.Input,
    (FSHonestProofPort.machine i.I i.n).cost≤K*(FSHonestProofBudget.size i+1)^d := by
  have n : B (fun i => i.n) := linear fun i => by unfold size;omega
  have N : B (fun i => FSHonestProofPort.room i.n) := (MerkleBounds.const 200).mul (n.add (MerkleBounds.const 1))
  have m : B (fun i => (i.I.machine Alg.commit).cost) := linear fun i => by unfold size;omega
  have r : B (fun i => (i.I.machine Alg.respond).cost) := linear fun i => by unfold size;omega
  have route := (MerkleBounds.const KM).mul (((MerkleBounds.const 10000).mul (N.add (MerkleBounds.const 1))).pow 2)
  have p₀ : B (fun i => (preM i).cost) := follow (route.of_le (fun _ => beginCommit_cost _))
    (follow (hold (normalized m) N) (follow (route.of_le (fun _ => commitFlat_cost _)) (route.of_le (fun _ => address_cost _))))
  have pc := normalized p₀
  have qc : B (fun i => (Q i).cost) := follow (route.of_le (fun _ => resumeFlat_cost _))
    (follow (route.of_le (fun _ => beginResponse_cost _)) (follow (hold r N)
      (follow (route.of_le (fun _ => checkResponse_cost _)) (follow (hold (clean N) N)
        (follow (route.of_le (fun _ => responseFlat_cost _)) (route.of_le (fun _ => finish_cost _)))))))
  have tag : B (fun i => (P i).time) := time pc
  let first := fun i => FDHSingleCall.initial (FSHonestProofPort.room i.n) i.n (P i).time
  have ident := ((MerkleBounds.const KM).mul ((N.add (MerkleBounds.const 2)).pow 2)).of_le (fun i => cost_idM_le (FSHonestProofPort.room i.n))
  have it := time ident
  have clock := (((MerkleBounds.const 2).mul ((it.add (MerkleBounds.const 2)).pow 2)).mul ident).of_le (fun i => ThresholdOracleClock.cost (idM (FSHonestProofPort.room i.n)))
  have ini : B (fun i => (first i).cost) := by apply Poly.of_le _ (fun i : Input => OutQ.cost_outQuery_le _ _);prices
  have tm := ini.of_le (fun i => (show (first i).time≤(first i).cost by unfold Machine.cost;omega))
  have ck := (((MerkleBounds.const 2).mul ((tm.add (MerkleBounds.const 2)).pow 2)).mul ini).of_le (fun i => ThresholdOracleClock.cost (first i))
  have qt := time qc
  have dc : B (fun i => (SaltedSignatureReducer.driver (first i) (Q i)).cost) := by
    apply Poly.of_le _ (fun i : Input => OutQ.cost_outQuery_le _ _);prices
  have dt := dc.of_le (fun i => (show (SaltedSignatureReducer.driver (first i) (Q i)).time≤(SaltedSignatureReducer.driver (first i) (Q i)).cost by unfold Machine.cost;omega))
  have L := N.add (MerkleBounds.const 1)
  have ls := (L.mul (L.add (MerkleBounds.const 11))).of_le (fun i => range_sum (FSHonestProofPort.room i.n+1))
  apply Poly.of_le _ (fun i : Input => SaltedReducerCost.aggregate (first i) (P i) (Q i) (List.range (FSHonestProofPort.room i.n+1)) i.n)
  unfold SaltedReducerCost.scale SaltedReducerCost.tapeCharge SaltedReducerCost.paddedCharge SaltedHandlerCost.states SaltedHandlerCost.count SaltedHandlerCost.clock
  prices
end Foundations.FSHonestProofBudget
