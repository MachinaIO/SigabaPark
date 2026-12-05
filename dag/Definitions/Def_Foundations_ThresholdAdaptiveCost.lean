import Definitions.Def_Foundations_ThresholdAdaptiveMachine

/-! End-to-end costs for the initialized adaptive compiler. All local resource
terms are the state counts and clocks of the three input tape programs. -/
namespace Foundations.ThresholdAdaptiveCost
open SigabaNeo SigabaNeo.Tape Cslib Turing MRoutine ThresholdAdaptiveMachine
open RejectionForward (prepCount cap work)

def forwardTime (Q L B : ℕ) := work (prepCount Q L) (cap Q L B)+queryTime Q L+work 3 (cap Q L B)
def forwardStates (Q L : ℕ) := 60*(prepCount Q L+3)+12
noncomputable def units (P : Programs) (Q L B : ℕ) :=
  1+L+forwardTime Q L B+forwardStates Q L+
    ∑ i,((P i).size+(P i).timeBoundT (fun _ => Q+B))

theorem port_states (p : XProg 42) (b : ℕ) : Fintype.card (port p b).State=p.size := by
  rw [port,states_fwdF,Nat.card_eq_fintype_card,XProg.card_state]

theorem aggregate (P : Programs) (Q L B : ℕ) :
    (∑ i,Fintype.card (family P Q L B i).State)≤units P Q L B ∧ clock P Q L B≤units P Q L B := by
  have h := ThresholdAdaptiveForward.resources (0:Fin 1) Q L B
  change _ ≤ forwardTime Q L B ∧ _ ≤ forwardStates Q L at h
  have zs : (∑ i,Fintype.card (family P Q L B i).State)=
      Fintype.card (ThresholdAdaptiveForward.routine (0:Fin 1) Q L B).State+∑ i,(P i).size := by
    rw [Fin.sum_univ_succ]; change _ + (∑ i,Fintype.card (port (P i) (Q+B)).State) = _
    exact congrArg (_ + ·) (Finset.sum_congr rfl (fun i _ => port_states (P i) (Q+B)))
  have zt : clock P Q L B=(ThresholdAdaptiveForward.routine (0:Fin 1) Q L B).time+
      ∑ i,(P i).timeBoundT (fun _ => Q+B) := by
    unfold clock;rw [Fin.sum_univ_succ];rfl
  rw [zs,zt,units,Finset.sum_add_distrib]
  omega

def driverBound (N V : ℕ) := (2*N+39)*(2+3*(V+3)*(V+10))

theorem driver_cost (A : Machine 2) (N V : ℕ) : (driver A N V).cost ≤ driverBound N V*A.cost := by
  have h := (InSubmit.cost_submit_le (QFetchU.machine [] V A) N).trans
    (Nat.mul_le_mul_left _ (QFetchU.machine_cost [] V A))
  simpa [driver,driverBound,InSubmit.subFactor,QFetchU.factor,Nat.mul_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem cost (A : Machine 2) (N V L B : ℕ) (P : Programs) :
    (machine A N V L B P).cost ≤ HashSignS.factK 4 1 (3^39+1)*
      (units P (driver A N V).time L B)^20*driverBound N V*A.cost := by
  let Q := (driver A N V).time
  let Y := units P Q L B
  have hy : 1≤Y := by unfold Y units;omega
  have hl : L≤Y := by unfold Y units;omega
  have y4 : Y≤Y^4 := Nat.le_self_pow (by decide) _
  have mul : Y^4≤(3^39+1)*Y^4 := Nat.le_mul_of_pos_left _ (by positivity)
  have lim := y4.trans mul
  have h := aggregate P Q L B
  have hf := HashSignS.factor_gen (family P Q L B) (clock P Q L B) L 0 (3^39+1) Y hy
    (h.1.trans lim) (h.2.trans lim) (hl.trans lim) (by omega)
    (by have hp : 1≤Y^4 := Nat.one_le_pow _ _ hy; nlinarith)
  exact (InlineFwd.cost_fwdMachine_le (m:=39) (family P Q L B) (driver A N V) [] (clock P Q L B) L).trans
    ((Nat.mul_le_mul hf (driver_cost A N V)).trans_eq (by ring))

theorem game {τ : Type} (A : Machine 2) (N V L B : ℕ) (P : Programs) (F : Fin 3 → Kernel)
    (host : Fin 1 × Word → StateT τ PMF Word) (hp : ∀ i,(P i).WF)
    (localLaw : ∀ i w s, w.length≤(driver A N V).time → s.length≤B →
      (P i).law (layout w [] s) = (F i w s).map (fun r => layout w r.1 r.2))
    (bounded : ∀ i w s, w.length≤(driver A N V).time → s.length≤B →
      ∀ r∈(F i w s).support,r.1.length≤L ∧ r.2.length≤B) (x : Word) (hx : x.length=N) (t : τ)
    (hv : ∀ a∈(oracle host F L (3,x) ([],t)).support, ∀ r∈(oracle host F L (2,[]) a.2).support,r.1.length≤V) :
    (machine A N V L B P).runWith host x t =
      (((oracle host F L (3,x) ([],t)).bind fun a => (oracle host F L (2,[]) a.2).bind fun r =>
        A.runWith (fun q => oracle host F L (q.1.castSucc.castSucc,q.2)) r.1 r.2).map (fun z => (z.1,z.2.2))) ∧
    (machine A N V L B P).cost ≤ HashSignS.factK 4 1 (3^39+1)*
      (units P (driver A N V).time L B)^20*driverBound N V*A.cost := by
  refine ⟨?_,cost ..⟩
  rw [simulated A N V L B P F host hp localLaw bounded x t,driver_law A N V _ x hx _ hv]

end Foundations.ThresholdAdaptiveCost
