import Definitions.Def_Foundations_FSUniformPorts
import Definitions.Def_Foundations_FSRealExecution
import Definitions.Def_Foundations_FSSharedBudget

/-! Total cost for the physical honest experiment, including native commitment
and response, the relation check, and all shared ROM lookups and log writes. -/
namespace Foundations.FSRealBudget
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM SigmaProtocol
open FSSharedBudget (Inputs pw)
open ElGamalM GlueP GGMHM FSSharedRoutes FSSharedDispatcher FSRealExecution
open MerkleBounds Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter ShamirRoot
open FSUniformPorts FSSharedHonestRoutes FSHonestAdmission
noncomputable def size (i : Inputs) := i.A.cost+i.C.cost+(i.I.machine Alg.commit).cost+(i.I.machine Alg.respond).cost+(pw i).length+i.n+i.h.maxInput+i.h.outLen
abbrev B := Poly size
local macro "prices" : tactic => `(tactic| (with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow))
private theorem dimA : B fun i => i.A.cost := linear (by intro;unfold size;omega)
private theorem dimC : B fun i => i.C.cost := linear (by intro;unfold size;omega)
private theorem dimW : B fun i => (pw i).length := linear (by intro;unfold size;omega)
private theorem dimN : B Inputs.n := linear (by intro;unfold size;omega)
private theorem dimX : B fun i => i.h.maxInput := linear (by intro;unfold size;omega)
private theorem dimL : B fun i => i.h.outLen := linear (by intro;unfold size;omega)
private theorem dimT : B fun i => i.A.time := dimA.of_le (by intro;unfold Machine.cost;omega)
private theorem commitCost : B fun i => (i.I.machine Alg.commit).cost := linear (by intro;unfold size;omega)
private theorem responseCost : B fun i => (i.I.machine Alg.respond).cost := linear (by intro;unfold size;omega)
private noncomputable abbrev cap (i : Inputs) := FSRealExecution.room (FSSharedSpace.stride i.A.time i.n i.n) i.A.time
private theorem capacity : B cap := by
  have t := dimT;have n := dimN
  unfold cap FSRealExecution.room FSSharedSpace.stride
  prices
private theorem follow {M L : Inputs → Machine} (a : B fun i => (M i).cost) (b : B fun i => (L i).cost) :
    B fun i => ((M i).andThenLin (L i)).cost :=
  (((MerkleBounds.const 500000).mul a).mul b).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)
private theorem hold {M : Inputs → Machine} {v : Inputs → ℕ} (a : B fun i => (M i).cost) (b : B v) :
    B fun i => (Carry.onFirst (M i) (v i)).cost :=
  ((((MerkleBounds.const 4).mul b).add (MerkleBounds.const 15921400)).mul a).of_le (fun _ => Carry.cost_onFirst_le ..)
open FSProverRoutes
private theorem clean {v : Inputs → ℕ} (b : B v) : B fun i => (OPRFOneMorePairResult.clean (v i)).cost := by
  have h (N : ℕ) : (OPRFOneMorePairResult.clean N).cost≤(KM+6*3^42*65*241)*(100*(N+1))^2 := by
    apply (cost_boundedM_le _ (OPRFOneMorePairResult.flags N).1 N).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    simp [OPRFOneMorePairResult.body,pcount,EtMM.pcount_pairP,pcount_putW,encodeTuple_cons,encodeTuple_nil];omega
  exact ((MerkleBounds.const _).mul (((MerkleBounds.const 100).mul (b.add (MerkleBounds.const 1))).pow 2)).of_le (fun _ => h _)
private noncomputable abbrev before (i : Inputs) := FSHonestProofPort.pre (i.I.machine Alg.commit) (FSHonestProofPort.room i.n)
private noncomputable abbrev afterM (i : Inputs) := FSHonestProofPort.post (i.I.machine Alg.respond) (FSHonestProofPort.room i.n)
private theorem components : (B fun i => (before i).cost) ∧ (B fun i => (afterM i).cost) := by
  have n := dimN
  have N : B (fun i => FSHonestProofPort.room i.n) := (MerkleBounds.const 200).mul (n.add (MerkleBounds.const 1))
  have m := commitCost;have r := responseCost
  have route := (MerkleBounds.const KM).mul (((MerkleBounds.const 10000).mul (N.add (MerkleBounds.const 1))).pow 2)
  have p₀ : B (fun i => (before i).cost) := follow (route.of_le (fun _ => beginCommit_cost _))
    (follow (hold (normalized m) N) (follow (route.of_le (fun _ => commitFlat_cost _)) (route.of_le (fun _ => address_cost _))))
  have qc : B (fun i => (afterM i).cost) := follow (route.of_le (fun _ => resumeFlat_cost _))
    (follow (route.of_le (fun _ => beginResponse_cost _)) (follow (hold r N)
      (follow (route.of_le (fun _ => checkResponse_cost _)) (follow (hold (clean N) N)
        (follow (route.of_le (fun _ => responseFlat_cost _)) (route.of_le (fun _ => finish_cost _)))))))
  exact ⟨p₀,qc⟩
private theorem expandG : Gate size fun _ n => expand n := by
  intro v hv
  simp only [expand,route,expandExpr,tuple,field,cat,framed,slice,lit,List.length_cons,List.length_nil];prices
private theorem addressG : Gate size fun _ n => addressArgs n := by
  intro v hv
  simp only [addressArgs,route,addressArgsExpr,tuple,field,cat,framed,slice,lit,List.length_cons,List.length_nil];prices
private theorem responseG : Gate size fun _ n => responseArgs n := by
  intro v hv
  simp only [responseArgs,route,responseArgsExpr,tuple,field,cat,framed,slice,lit,List.length_cons,List.length_nil];prices
private theorem repeatG : Gate size fun _ n => repeatReq n := by
  intro v hv
  simp only [repeatReq,route,repeatReqExpr,tuple,field,cat,framed,slice,lit,List.length_cons,List.length_nil];prices
private theorem hashStage : Gate size fun i d => FSLoggedHashPort.machine false i.h i.A.time (d+i.h.outLen) := by
  intro v hv
  have t := dimT;have x := dimX;have l := dimL
  let u := fun i => v i+i.h.outLen
  have hu : B u := hv.add l
  have hmid : B fun i => (FSLoggedHashPort.mid (i.h) i.A.time (u i)).bound := by
    simp only [FSLoggedHashPort.mid,first,FSLoggedHashPort.cache,FSCacheTape.bound,Carry.onFirstFactor,FSLoggedHashPort.bytes];prices
  have pr : B fun i => (FSLoggedHashPort.prep false i.h.maxInput (u i)).bound := by
    simp only [FSLoggedHashPort.prep,FSLoggedHashPort.layout,route,Bool.false_eq_true,ite_false,tuple,field,cat,framed,slice,lit,List.length_cons,List.length_nil];prices
  have last : B fun i => (FSLoggedHashPort.finish (FSLoggedHashPort.mid i.h i.A.time (u i)).bound).bound := by
    simp only [FSLoggedHashPort.finish,FSLoggedHashPort.finishExpr,route,blank,tuple,field,cat,framed,slice,lit,List.length_cons,List.length_nil];prices
  exact ((MerkleBounds.const 500000).mul pr).mul (((MerkleBounds.const 500000).mul hmid).mul last)
private theorem honest : Gate size fun i n => FSSharedHonest.machine (i.I.machine Alg.commit) (i.I.machine Alg.respond) i.h i.A.time i.n n := by
  apply compose (assemble (f:=fun i => box (before i)) components.1)
  apply compose expandG
  apply compose addressG
  apply compose
  · intro v hv
    exact assemble (hashStage v hv) v hv
  apply compose expandG
  apply compose responseG
  exact assemble (f:=fun i => box (afterM i)) components.2
private theorem checkedG : Gate size fun i n => FSSharedRealPort.checked (pw i) i.I i.C i.h i.A.time i.n n := by
  unfold FSSharedRealPort.checked
  apply compose repeatG
  apply compose (g:=fun i => FSSharedRealPort.accept (pw i) i.I i.h i.A.time i.n) (assemble (f:=fun i => box i.C) dimC)
  unfold FSSharedRealPort.accept
  apply compose
  · intro v hv;have h := dimW
    simp only [realArgs,route,realArgsExpr,tuple,field,cat,framed,slice,lit,List.length_cons,List.length_nil];prices
  exact branch passed honest
private noncomputable abbrev F (i : Inputs) := FSRealExecution.rawPlan (pw i) i.p i.I i.C i.h i.n i.A.time
theorem uniform : ∃ K d : ℕ,∀ i : Inputs,
    (ROMStatefulDriver.machine (FSRealExecution.rawPlan (pw i) i.p i.I i.C i.h i.n i.A.time) i.A 0 (state empty)).cost≤K*(size i+1)^d := by
  apply FSUniformPorts.driver dimA
  intro j
  have beforeCost : B fun i => ((F i j).before).cost := by
    fin_cases j
    · exact (checkedG cap capacity).of_le (fun _ => Stage.cost _)
    · exact (publicGate dimT dimX dimL cap capacity).of_le (fun _ => Stage.cost _)
  apply (FSUniformPorts.normalized beforeCost).add
  apply FSUniformPorts.normalized
  fin_cases j
  · exact (checkedG cap capacity).of_le (fun _ => Stage.cost _)
  · exact (publicGate dimT dimX dimL cap capacity).of_le (fun _ => Stage.cost _)
end Foundations.FSRealBudget
