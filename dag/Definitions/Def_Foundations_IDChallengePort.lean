import Definitions.Def_Foundations_IDDispatchResources
/-! # The normalized client's single external commitment port
The transcript stream is supplied locally. Of the four source channels only
a fresh open can issue a query. A zero-session game always answers locally.
The tag field of the dispatch packet is the fixed empty word. -/
namespace Foundations.IDChallengePort
open SigabaNeo Cslib IDHostCircuit IDOptionalPort IDDispatchCall MerkleBounds MRoutine EtMR SigabaNeo.Tape
open IDRequestRoute (Arg)
noncomputable def gate (i : Arg) (ch : Fin 4) :=
  if ch=2 ∧ i.r≠0 then ((IDRequestRoute.route false ch).gate i).M
  else ((literal IDRequestRoute.input []).gate i).M
noncomputable def request {r h : ℕ} (ch : Fin 4) (q : IDHostCircuit.W) (active : Bool)
    (ss : Fin r → IDNormalSlot.Slot h) :=
  if ch=2 then IDRequestRoute.target false ch q active [] ss else none
theorem decision {h : ℕ} (i : Arg) (ch : Fin 4) (q : IDHostCircuit.W) (active : Bool)
    (ss : Fin i.r → IDNormalSlot.Slot h) (cap : (IDRequestRoute.packet q active [] ss).length ≤ i.N) :
    (gate i ch).run (IDRequestRoute.packet q active [] ss)=PMF.pure (IDRequestRoute.optionWord (request ch q active ss)) := by
  by_cases c : ch=2 ∧ i.r≠0
  · rw [gate,if_pos c,request,if_pos c.1]
    exact IDRequestRoute.execution i false ch q active [] ss ⟨⟨0,by omega⟩,rfl⟩ cap
  · rw [gate,if_neg c]
    have localRun := (literal IDRequestRoute.input []).run i ⟨_,cap⟩
    apply localRun.trans
    apply congrArg PMF.pure
    change []=_
    by_cases e : ch=2
    · subst ch
      have zero : i.r=0 := by omega
      have empty : IDRepeatedHost.readSlot (r:=i.r) q=none := by
        cases s : IDRepeatedHost.readSlot (r:=i.r) q with
        | none => rfl
        | some a => have lt := a.1.isLt;omega
      cases active <;> simp [request,IDRequestRoute.target,empty,IDRequestRoute.optionWord]
    · simp [request,e,IDRequestRoute.optionWord]
theorem forwards {h : ℕ} {τ : Type} (i : Arg) (ch : Fin 4) (q : IDHostCircuit.W) (active : Bool)
    (ss : Fin i.r → IDNormalSlot.Slot h) (cap : (IDRequestRoute.packet q active [] ss).length ≤ i.N)
    (lim B : ℕ) (v : Store 42) (pkt : v 40=IDRequestRoute.packet q active [] ss)
    (fit : Fits v (fun _ => B)) (dt : (gate i ch).time ≤ B)
    (blank : v 41=[]) (out : v 37=[]) (mark : v 35=[]) (O : Fin 1 × IDHostCircuit.W → StateT τ PMF IDHostCircuit.W) :
    let D := gate i ch
    Relay.FwdRuns O (fwdF (engine D (0:Fin 1) lim) (clock D B lim)) (G D q v)
      (ProbOracleComp.runWith O (result D 0 lim q v (request ch q active ss))) := by
  apply IDDispatchCall.runs _ _ _ _ _ _ _ _ fit dt blank out mark O
  rw [pkt]
  exact decision i ch q active ss cap

theorem cost : ∃ K d : ℕ,∀ (i : Arg) (ch : Fin 4), (gate i ch).cost≤K*(IDRequestRoute.size i+1)^d := by
  obtain ⟨K,d,route⟩ := IDRequestRoute.uniform
  have p := (literal IDRequestRoute.input []).cost.of_le (fun i => ((literal IDRequestRoute.input []).gate i).cost)
  let z : Arg × Fin 4 → ℕ := fun a => IDRequestRoute.size a.1
  have routed : Poly z (fun a => (((IDRequestRoute.route false a.2).gate a.1).M).cost) := ⟨K,d,fun a => route a.1 false a.2⟩
  obtain ⟨L,e,small⟩ := p
  have localCost : Poly z (fun a => (((literal IDRequestRoute.input []).gate a.1).M).cost) := ⟨L,e,fun a => small a.1⟩
  obtain ⟨A,b,all⟩ := routed.add localCost
  refine ⟨A,b,fun i ch => ?_⟩
  apply LE.le.trans _ (all (i,ch))
  unfold gate
  split
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_left _ _
end Foundations.IDChallengePort
