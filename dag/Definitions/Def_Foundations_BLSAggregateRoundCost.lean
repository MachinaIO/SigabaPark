import Definitions.Def_Foundations_BLSAggregateRowCost
import Definitions.Def_Foundations_BLSAggregateFrameCost
import Definitions.Def_Foundations_BLSAggregateRowParseCost
import Definitions.Def_Foundations_BLSAggregateRound
namespace Foundations.BLSAggregateRoundCost
open SigabaNeo Cslib ROM Pairing BLSRecognition ShamirRoot MerkleBounds Cascade.PacketRoute Cascade.PacketChain
open BLSRouteCost BLSAggregateFoldCostBase BLSAggregateRound
def parserArgs (i : Args) (b : ℕ) : BLSAggregateRowParseCost.Args := ⟨_,_,i.r,i.k,b⟩
theorem parser (pop : Bool) : C (fun i b => BLSAggregateRowParseCost.stage (parserArgs i b) pop b) := by
  intro b hb
  obtain ⟨K,d,h⟩ := BLSAggregateRowParseCost.bounded pop BLSAggregateRowParseCost.Args.B
    (linear (by intro i;unfold BLSAggregateRowParseCost.size;omega))
  have hr : P (fun i => i.r.machine.cost) := linear (by intro i;unfold size BLSAggregateReplyCost.size;omega)
  have hk : P (fun i => i.k.machine.cost) := linear (by intro i;unfold size BLSAggregateReplyCost.size;omega)
  exact ((const K).mul ((((hb.add hr).add hk).add (const 1)).pow d)).of_le fun i => h (parserArgs i (b i))
noncomputable def advance (i : Args) (pop : Bool) (B : ℕ) :=
  chain (first B (BLSAggregateFrame.machine B)) fun C => carry (swap C) BLSAggregateFrame.machine fun D =>
    chain (merge D) fun E => carry (parseArgs E) (fun b => BLSAggregateRowParseCost.stage (parserArgs i b) pop b) fun F =>
      chain (openParsed F) fun G => chain (order G) fun H => chain (BLSAggregateRowStep.machine i.p i.transfer pop i.Q i.t i.L i.N H) update
theorem advanceBound (pop : Bool) : C (fun i b => BLSAggregateRoundCost.advance i pop b) := by
  have hf := BLSAggregateFrameCost.uniform (z:=size)
  have h := chainP openParsed_bound (chainP order_bound (chainP (BLSAggregateRowCost.step pop) update_bound))
  exact chainP (firstP hf) (chainP swap_bound (chainP (firstP hf) (chainP merge_bound
    (chainP parseArgs_bound (chainP (firstP (parser pop)) h)))))
noncomputable def stage (i : Args) (pop : Bool) := BLSAggregatePorts.gated BLSFuelMachine.nonempty gate (BLSAggregateRoundCost.advance i pop)
theorem bounded (pop : Bool) : C (fun i => stage i pop) :=
  chainP gate_bound (admission (S:=fun _ w => w≠[]) (fun _ => BLSFuelMachine.nonempty) (const BLSFuelMachine.nonempty.machine.cost) (advanceBound pop))
end Foundations.BLSAggregateRoundCost
