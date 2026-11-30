import Definitions.Def_Foundations_ThresholdAdaptiveExchange
import Definitions.Def_Foundations_ThresholdAdaptiveCost

/-! A two-host-channel adaptive machine for threshold GS. Both encryption
and partial-decryption calls preserve the host's query history. Two local
programs fetch the adversary's public view and install the private state. -/
namespace Foundations.ThresholdGSWordMachine
open SigabaNeo SigabaNeo.Tape Prog Cslib Turing MRoutine ThresholdAdaptiveMachine ThresholdAdaptiveExchange
open RejectionForward (cap work prepCount)
abbrev PairPrograms := Fin 2 → XProg 42
abbrev Returned := Word → Word → Word → PMF (Word × Word)

noncomputable def family (P H : PairPrograms) (Q L B : ℕ) : Fin 4 → Relay.FwdRoutine 42 2 :=
  Fin.append (fun o => channel o Q L B (P o)) (fun i => port (H i) (Q+B) 2)
noncomputable def clock (P H : PairPrograms) (Q L B : ℕ) := ∑ i,(family P H Q L B i).time

noncomputable def machine (A : Machine 2) (N V L B R : ℕ) (P H : PairPrograms) : Machine 2 :=
  let D := driver A N V
  InlineFwd.fwdMachine (m:=39) (family P H D.time L B) D [] (clock P H D.time L B) R

noncomputable def oracle {τ : Type} (host : Fin 2 × Word → StateT τ PMF Word)
    (F : Fin 2 → Returned) (init : Fin 2 → Kernel) (L : ℕ) :
    Fin 4 × Word → StateT (Word × τ) PMF Word :=
  fun (o,w) (s,t) => Fin.append
    (fun j => (host (j,w) t).bind fun z => (F j w s (z.1.take L)).map fun r => (r.1,(r.2,z.2)))
    (fun i => (init i w s).map fun r => (r.1,(r.2,t))) o

theorem run {τ : Type} (A : Machine 2) (N V L B R : ℕ) (P H : PairPrograms)
    (F : Fin 2 → Returned) (init : Fin 2 → Kernel) (host : Fin 2 × Word → StateT τ PMF Word)
    (wfP : ∀ i,(P i).WF) (wfH : ∀ i,(H i).WF)
    (ret : ∀ i w s a,w.length≤(driver A N V).time → s.length≤B →
      (P i).law (received w s a L)=(F i w s (a.take L)).map (fun r => layout w r.1 r.2))
    (loc : ∀ i w s,w.length≤(driver A N V).time → s.length≤B →
      (H i).law (layout w [] s)=(init i w s).map (fun r => layout w r.1 r.2))
    (boundP : ∀ i w s a,w.length≤(driver A N V).time → s.length≤B → a.length≤L →
      ∀ r∈(F i w s a).support,r.1.length≤R ∧ r.2.length≤B)
    (boundH : ∀ i w s,w.length≤(driver A N V).time → s.length≤B →
      ∀ r∈(init i w s).support,r.1.length≤R ∧ r.2.length≤B) (x : Word) (t : τ) :
    (machine A N V L B R P H).runWith host x t =
      ((driver A N V).runWith (oracle host F init L) x ([],t)).map (fun r => (r.1,r.2.2)) := by
  let Q := (driver A N V).time
  apply InlineFwd.runWith_fwdMachine (m:=39) _ _ _ _ _ host id (fun s : Word => s.length≤B)
    (oracle host F init L) _ _ _ [] (by simp) rfl
  · exact fun o => Finset.single_le_sum (f := fun i => (family P H Q L B i).time) (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
  · intro o w s hw hs
    induction o using Fin.addCases (m:=2) (n:=2) with
    | left i =>
      have hh := ThresholdAdaptiveExchange.law host i Q L B (P i) (wfP i) w s hw hs
      simpa [family,oracle,Fin.append,ret i w s _ hw hs,PMF.map_bind,PMF.map_comp,Function.comp_def,layout] using hh
    | right i =>
      have hh := local_law host (H i) (wfH i) (Q+B) w s (by change w.length≤Q at hw;omega) (by change s.length≤B at hs;omega)
      rw [loc i w s hw hs] at hh
      simpa only [family,oracle,Fin.append,Fin.addCases_right,PMF.map_comp,Function.comp_def,id_eq,layout] using hh
  · intro o w s t' hw hs
    induction o using Fin.addCases (m:=2) (n:=2) with
    | left i =>
      intro r hr
      simp only [oracle,Fin.append,Fin.addCases_left] at hr
      obtain ⟨z,_,hz⟩ := (PMF.mem_support_bind_iff ..).mp hr
      obtain ⟨j,hj,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      exact (boundP i w s _ hw hs (List.length_take_le ..) j hj).symm
    | right i =>
      intro r hr
      simp only [oracle,Fin.append,Fin.addCases_right] at hr
      obtain ⟨j,hj,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact (boundH i w s hw hs j hj).symm

noncomputable def sizeBound (P H : PairPrograms) (Q L B R : ℕ) :=
  R+1+2*(work (prepCount Q L) (cap Q L B)+queryTime Q L+60*prepCount Q L+12)+
    ∑ i, ((P i).timeBoundT (fun _ => cap Q L B)+(P i).size+(H i).timeBoundT (fun _ => Q+B)+(H i).size)

theorem resources (P H : PairPrograms) (Q L B R : ℕ) :
    (∑ i,Fintype.card (family P H Q L B i).State)≤sizeBound P H Q L B R ∧
    clock P H Q L B≤sizeBound P H Q L B R := by
  have h₀ := ThresholdAdaptiveExchange.resources (0:Fin 2) Q L B (P 0)
  have h₁ := ThresholdAdaptiveExchange.resources (1:Fin 2) Q L B (P 1)
  have hc (i : Fin 2) : Fintype.card (port (H i) (Q+B) 2).State=(H i).size := by
    rw [port,states_fwdF,Nat.card_eq_fintype_card,XProg.card_state]
  simp only [clock,sizeBound,Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero]
  change Fintype.card (channel (0:Fin 2) Q L B (P 0)).State + (Fintype.card (channel (1:Fin 2) Q L B (P 1)).State +
    (Fintype.card (port (H 0) (Q+B) 2).State+Fintype.card (port (H 1) (Q+B) 2).State))≤_ ∧
    (channel (0:Fin 2) Q L B (P 0)).time+((channel (1:Fin 2) Q L B (P 1)).time+
      ((H 0).timeBoundT (fun _ => Q+B)+(H 1).timeBoundT (fun _ => Q+B)))≤_
  rw [hc,hc]
  norm_num only [Fin.succ_zero_eq_one] at *
  omega

theorem cost (A : Machine 2) (N V L B R : ℕ) (P H : PairPrograms) :
    (machine A N V L B R P H).cost ≤ HashSignS.factK 4 2 (3^39+1)*
      (sizeBound P H (driver A N V).time L B R)^20*ThresholdAdaptiveCost.driverBound N V*A.cost := by
  let Q := (driver A N V).time
  let Y := sizeBound P H Q L B R
  have hy : 1≤Y := by unfold Y sizeBound;omega
  have hl : R≤Y := by unfold Y sizeBound;omega
  have y4 : Y≤Y^4 := Nat.le_self_pow (by decide) _
  have lim := y4.trans (show Y^4≤(3^39+1)*Y^4 from Nat.le_mul_of_pos_left _ (by positivity))
  have h := resources P H Q L B R
  have hf := HashSignS.factor_gen (family P H Q L B) (clock P H Q L B) R 0 (3^39+1) Y hy
    (h.1.trans lim) (h.2.trans lim) (hl.trans lim) (by omega)
    (by have hp : 1≤Y^4 := Nat.one_le_pow _ _ hy; nlinarith)
  exact (InlineFwd.cost_fwdMachine_le (m:=39) (family P H Q L B) (driver A N V) [] (clock P H Q L B) R).trans
    ((Nat.mul_le_mul hf (ThresholdAdaptiveCost.driver_cost A N V)).trans_eq (by ring))

theorem game {τ : Type} (A : Machine 2) (N V L B R : ℕ) (P H : PairPrograms)
    (F : Fin 2 → Returned) (init : Fin 2 → Kernel) (host : Fin 2 × Word → StateT τ PMF Word)
    (wfP : ∀ i,(P i).WF) (wfH : ∀ i,(H i).WF)
    (ret : ∀ i w s a,w.length≤(driver A N V).time → s.length≤B →
      (P i).law (received w s a L)=(F i w s (a.take L)).map (fun r => layout w r.1 r.2))
    (loc : ∀ i w s,w.length≤(driver A N V).time → s.length≤B →
      (H i).law (layout w [] s)=(init i w s).map (fun r => layout w r.1 r.2))
    (boundP : ∀ i w s a,w.length≤(driver A N V).time → s.length≤B → a.length≤L →
      ∀ r∈(F i w s a).support,r.1.length≤R ∧ r.2.length≤B)
    (boundH : ∀ i w s,w.length≤(driver A N V).time → s.length≤B →
      ∀ r∈(init i w s).support,r.1.length≤R ∧ r.2.length≤B) (x : Word) (hx : x.length=N) (t : τ)
    (hv : ∀ a∈(oracle host F init L (3,x) ([],t)).support, ∀ r∈(oracle host F init L (2,[]) a.2).support,r.1.length≤V) :
    (machine A N V L B R P H).runWith host x t =
      (((oracle host F init L (3,x) ([],t)).bind fun a => (oracle host F init L (2,[]) a.2).bind fun r =>
        A.runWith (fun q => oracle host F init L (q.1.castSucc.castSucc,q.2)) r.1 r.2).map (fun z => (z.1,z.2.2))) ∧
    (machine A N V L B R P H).cost ≤ HashSignS.factK 4 2 (3^39+1)*
      (sizeBound P H (driver A N V).time L B R)^20*ThresholdAdaptiveCost.driverBound N V*A.cost := by
  refine ⟨?_,cost ..⟩
  rw [run A N V L B R P H F init host wfP wfH ret loc boundP boundH x t,driver_law A N V _ x hx _ hv]

end Foundations.ThresholdGSWordMachine
