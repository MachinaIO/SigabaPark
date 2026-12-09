import Definitions.Def_Foundations_NonceTerminalCost

/-! Adaptive two-port driver for threshold RSA. Port zero forwards ordinary
left/right queries. The local auxiliary port can be called arbitrarily often
by the adversary, including before and between challenges. -/
namespace Foundations.ThresholdRSAForward
open SigabaNeo CSM NonceSealTape NonceTerminalLocal NonceTerminalRoutines NonceRouteWorkspace
open NonceTerminalMachine (handlers host joined)
open NonceTerminalCost (budget)
noncomputable def reduction (A : Machine 2) (D R : ℕ) (F : Machine) :=
  InlineFwd.fwdMachine (handlers D R F) A [] (max (pass D R F).time (terminal D R F).time) (max R F.time)

theorem run {σ : Type} (V : Machine 2) (D R : ℕ) (F : Machine) (hD : V.time≤D)
    (O : Fin 1 × W → StateT σ PMF W) (hR : ∀ w s, ∀ z ∈ (O (0,w) s).support,z.1.length≤R)
    (x : W) (s : σ) :
    (reduction V D R F).runWith O x s
      = V.runWith (host O F) x s := by
  let J := host O F
  have mapV := Relay.runWith_stateMap J (joined O F) (fun v => ((),v)) (fun _ _ => rfl) (V.machine.runOracle V.time x) s
  change V.runWith _ x ((),s) = (V.runWith J x s).map _ at mapV
  have fw := InlineFwd.runWith_fwdMachine (handlers D R F) V [] (max (pass D R F).time (terminal D R F).time)
    (max R F.time) O (fun _ : Unit => ([] : W)) (fun _ => True) (joined O F)
    (by intro o; by_cases e : o=0
        · rw [handlers,if_pos e]; exact Nat.le_max_left _ _
        · rw [handlers,if_neg e]; exact Nat.le_max_right _ _)
    (by
      intro o q _ hq _
      by_cases e : o=0
      · simpa [handlers,e,joined,host,PMF.map_comp,Function.comp_def] using pass_law O D R F q (hq.trans hD) (hR q)
      · simpa [handlers,e,joined,host,PMF.map_comp,Function.comp_def] using terminal_law O D R F q (hq.trans hD))
    (by
      intro o q _ u _ _ z hz
      obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      refine ⟨trivial,?_⟩
      unfold host at ha
      split at ha
      · exact (hR _ _ _ ha).trans (Nat.le_max_left ..)
      · obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
        exact (ElGamalM.length_le_time_of_mem F _ w hw).trans (Nat.le_max_right ..))
    () trivial rfl x s
  rw [reduction,fw,mapV,PMF.map_comp]
  exact PMF.map_id _

theorem cost (A : Machine 2) (D R : ℕ) (F : Machine) :
    (reduction A D R F).cost ≤ RedJointCost.factorFor 2 1*(budget D R F)^20 *
      A.cost := by
  let n := span D R F
  let C := carrier n
  let H := NonceTerminalMachine.handlers D R F
  let P := NonceTerminalWire.passM n
  let S := NonceTerminalWire.afterM n
  let X := localM n F
  let Y := budget D R F
  let B := space n F
  have hp : P.cost ≤ glueBudget n := NonceTerminalWire.pass_cost n
  have hs : S.cost ≤ glueBudget n := NonceTerminalWire.after_cost n
  have hx : X.cost ≤ localBudget n F.cost := local_cost n F
  have he : nn C=nn (carrier 0)+4096*n := width_eq n
  have hB : 4*nn C+4+P.cost+S.cost+X.cost=B := rfl
  have by' : B ≤ Y := by
    rw [← hB,he]
    change _ ≤ 4*(nn (carrier 0)+4096*n)+4+2*glueBudget n+localBudget n F.cost+max R F.time
    omega
  have hD : D≤n := by dsimp [n,span]; omega
  have hy : 1≤Y := by omega
  have h₁ := RedJointCost.exchange C (ops:=1) 0 (pad n F) P S (tp ..) (ta ..) D R B Y false
    hy (by omega) (by omega) by' (by omega) (by omega)
  have h₂ := RedJointCost.local_bound C 1 (pad n F) X (tl ..) D B Y false
    hy (by omega) (by omega) by' (by omega)
  have hk' (A : Machine) (h : A.cost≤Y) := (EtMR.pow_tapes_le A).trans h
  have hk : 3^(tapes n F)≤Y := by
    change 3^max P.tapes (max S.tapes X.tapes) ≤ Y
    have hu (a b : ℕ) (h : 3^a≤Y) (h' : 3^b≤Y) : 3^max a b≤Y := by
      rcases le_total a b with g|g
      · rwa [max_eq_right g]
      · rwa [max_eq_left g]
    exact hu _ _ (hk' P (by omega)) (hu _ _ (hk' S (by omega)) (hk' X (by omega)))
  have lim : max R F.time ≤ Y := by dsimp [Y,budget]; omega
  have hw := RedJointCost.factorFor_le H (max (pass D R F).time (terminal D R F).time) (max R F.time) Y hy hk
    (by intro o; by_cases e : o=0
        · simpa only [H,NonceTerminalMachine.handlers,e,ite_true] using (show Fintype.card (pass D R F).State ≤ _ from h₁.2)
        · simpa only [H,NonceTerminalMachine.handlers,e,ite_false] using (show Fintype.card (terminal D R F).State ≤ _ from h₂.2))
    (max_le h₁.1 h₂.1) lim
  exact (InlineFwd.cost_fwdMachine_le ..).trans (Nat.mul_le_mul_right _ hw)

end Foundations.ThresholdRSAForward
