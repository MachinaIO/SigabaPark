import Definitions.Def_Foundations_BLSAggregatePublic
import Definitions.Def_Foundations_BLSAggregateReplyCost
/-! # Uniform cost of every aggregate BLS ordinary oracle port -/
namespace Foundations.BLSAggregatePublicCost
open SigabaNeo Cslib ROM Pairing BLSRecognition ShamirRoot MerkleBounds Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter
open BLSRouteCost BLSAggregateReplyCost BLSAggregatePortRoutes BLSAggregatePorts
abbrev A := BLSAggregateReplyCost.Args
theorem core (pop hash : Bool) : C (fun i b => BLSAggregatePorts.core i.p pop hash i.Q i.t i.L i.N b) :=
  chainP (callArgs_bound hash) (chainP (firstP (completed pop hash)) (chainP flatten_bound store_bound))
theorem budget (pop hash : Bool) : C (fun i b => BLSAggregatePorts.budget i.p pop hash i.Q i.t i.L i.N b) := by
  cases hash
  · simp only [BLSAggregatePorts.budget,Bool.false_eq_true,ite_false]
    apply chainP quotaGate_bound
    exact (admission (S:=fun _ w => w≠[]) (fun _ => BLSFuelMachine.nonempty) (const BLSFuelMachine.nonempty.machine.cost) (core pop false))
  · simp only [BLSAggregatePorts.budget,ite_true]
    exact core pop true
noncomputable def msg (i : A) (pop hash : Bool) :=
  gated i.r BLSAggregatePortRoutes.messageGate (BLSAggregatePorts.budget i.p pop hash i.Q i.t i.L i.N)
theorem message (pop hash : Bool) : C (fun i => msg i pop hash) :=
  chainP BLSAggregatePortRoutes.messageGate_bound
    (admission BLSAggregateReplyCost.Args.r (linear (by intro i;unfold size;omega)) (budget pop hash))
noncomputable def checked (i : A) := gated i.k keyGate (msg i false true)
noncomputable def keyed (i : A) (b : ℕ) := gated (BLSPairFormat.recognizer b) openPair (checked i) b
theorem key : C keyed := by
  have ck : C checked := chainP keyGate_bound (admission BLSAggregateReplyCost.Args.k (linear (by intro i;unfold size;omega)) (message false true))
  intro b hb
  have hr : P (fun i => (BLSPairFormat.recognizer (b i)).machine.cost) :=
    ((const _).mul ((((const 30).mul hb).add (const 50)).pow 2)).of_le fun i => BLSPairFormat.cost _
  exact GQCost.sqStage (openPair_bound b hb) (admission (fun i => BLSPairFormat.recognizer (b i)) hr ck _ (openPair_bound b hb))
noncomputable def ordinary (i : A) (pop hash : Bool) (b : ℕ) :=
  chain (BLSQuotaPorts.openState b) fun c => if hash && !pop then keyed i c else chain (own c) (msg i pop hash)
theorem public_bound (pop hash : Bool) : C (fun i b => ordinary i pop hash b) := by
  cases pop <;> cases hash <;> simp only [ordinary,Bool.not_false,Bool.not_true,Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false,ite_true]
  · exact chainP openState (chainP own_bound (message false false))
  · exact chainP openState key
  · exact chainP openState (chainP own_bound (message true false))
  · exact chainP openState (chainP own_bound (message true true))
open BLSAggregatePossession in
theorem popArgs : C (fun _ b => replyArg b) := by
  intro b hb
  simp only [replyArg,replyArgW,route,tuple,framed,lit,cat,test,field,slice,List.length_cons,List.length_nil]
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
noncomputable def possession (i : A) (b : ℕ) :=
  chain (BLSQuotaPorts.openState b) fun c => gated i.k BLSAggregatePossession.admit
    (BLSAggregatePossession.authorized i.p i.Q i.t i.L i.N) c
open BLSAggregatePossession in
theorem possession_bound : C possession := by
  have he : C (fun i b => afterEq i.p b) :=
    chainP unbox_bound (chainP popArgs (chainP (firstP (source true)) store_bound))
  have ha : C (fun i b => afterLookup i.p b) := chainP flat_bound (chainP cmpArg_bound (chainP (firstP cmp) he))
  exact chainP openState (chainP admit_bound (admission BLSAggregateReplyCost.Args.k (linear (by intro i;unfold size;omega))
    (chainP lookupArg_bound (chainP (firstP lookup) ha))))
theorem uniform : ∃ K d : ℕ, ∀ {I : Type} (G : Certified.Params) (c : I ↪ ROM.Word)
    (S : Subgroup G) (R : Message c) (pop : Bool) (Q t L N B : ℕ) (o : Fin (if pop then 3 else 2)),
    (BLSAggregatePublic.port G c S R pop Q t L N B o).cost ≤
      K*(size ⟨⟨G,Q,t,L⟩,N,B,_,_,R,S⟩+1)^d := by
  have hb : P BLSAggregateReplyCost.Args.B := linear (by intro i;unfold size;omega)
  have h (pop hash : Bool) : P (fun i => (ordinary i pop hash i.B).M.cost) := (public_bound pop hash _ hb).of_le fun i => (ordinary i pop hash i.B).cost
  have hp : P (fun i => (possession i i.B).M.cost) := (possession_bound _ hb).of_le fun i => (possession i i.B).cost
  obtain ⟨K,d,hh⟩ := ((((h false false).add (h false true)).add (h true false)).add (h true true)).add hp
  refine ⟨K,d,?_⟩
  intro I G c S R pop Q t L N B o
  let i : A := ⟨⟨G,Q,t,L⟩,N,B,_,_,R,S⟩
  have fit : (ordinary i false false i.B).M.cost+(ordinary i false true i.B).M.cost+
      (ordinary i true false i.B).M.cost+(ordinary i true true i.B).M.cost+(possession i i.B).M.cost≤K*(size i+1)^d := hh i
  have select (a b c d e t : ℕ) (h : a+b+c+d+e≤t) : a≤t ∧ b≤t ∧ c≤t ∧ d≤t ∧ e≤t := by omega
  obtain ⟨fa,fb,fc,fd,fe⟩ := select _ _ _ _ _ _ fit
  have a0 (flag : Bool) : (ordinary i flag false i.B).M.cost≤K*(size i+1)^d := by
    cases flag
    · exact fa
    · exact fc
  have a1 (flag : Bool) : (ordinary i flag true i.B).M.cost≤K*(size i+1)^d := by
    cases flag
    · exact fb
    · exact fd
  unfold BLSAggregatePublic.port
  by_cases hz : o.val=0
  · rw [if_pos hz]
    exact a0 pop
  rw [if_neg hz]
  by_cases ho : o.val=1
  · rw [if_pos ho]
    exact a1 pop
  · rw [if_neg ho]
    exact fe
end Foundations.BLSAggregatePublicCost
