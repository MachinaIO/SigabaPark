import Definitions.Def_Foundations_SealedTagTrialPorts

/-! Compile the source machine, stateful selected-MAC transactions and terminal extraction. -/
namespace Foundations.SealedTagTrialDriver
open SigabaNeo Cslib Turing EtMR
open SealedTagOneSignature (History W candidate)
open SealedTagAppendTape (state)
open SealedTagTrialPorts (Params host)
noncomputable def core (A : Machine 1) (n : ℕ) := OutQ.outQuery (ThresholdOracleClock.machine A) (2*n+2)
noncomputable def config (p : MAC.Params) (A : Machine 1) (R v n t j : ℕ) : Params :=
  ⟨p,(core A n).time,R,v,n,t,A.time,j⟩
noncomputable def compile (a : Params) (V : Machine 2) :=
  InlineFwd.fwdMachine a.ports V (state []) (∑ i, (a.ports i).time) (max a.width (2*a.n+2))
noncomputable def machine (p : MAC.Params) (A : Machine 1) (R v n t j : ℕ) :=
  compile (config p A R v n t j) (core A n)
theorem compiled {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (a : Params) (V : Machine 2) (clock : V.time=a.T)
    (x : W) (u : σ) :
    (compile a V).runWith O x u=((V.runWith (host a O) x ([],u)).map fun z => (z.1,z.2.2)) := by
  apply InlineFwd.runWith_fwdMachine _ _ _ _ _ O state (SealedTagTrialSpace.Safe a.H a.width a.n) (host a O)
    (fun i => Finset.single_le_sum (fun k _ => Nat.zero_le ((a.ports k).time)) (Finset.mem_univ i)) _ _ [] (SealedTagTrialSpace.empty ..) rfl
  · intro i q rs hq hs
    exact SealedTagTrialPorts.portLaw O a i q rs (clock ▸ hq) hs
  · intro i q rs s hq hs z hz
    by_cases e : i=0
    · simp only [host,e,ite_true] at hz
      obtain ⟨y,hy,hr⟩ := (PMF.mem_support_bind_iff ..).mp hz
      obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      have h := SealedTagTrialSpace.advance a.p a.H a.T a.R a.v a.n a.t a.j q y.1 rs (clock ▸ hq) hs w hw
      exact ⟨h.1,h.2.trans (Nat.le_max_left ..)⟩
    · simp only [host,e,ite_false,PMF.mem_support_pure_iff] at hz;subst z
      exact ⟨hs,(SealedTagTrialPorts.output ..).trans (Nat.le_max_right ..)⟩
noncomputable def encryption {σ : Type} (a : Params) (O : Fin 1 × W → StateT σ PMF W)
    (q : Fin 1 × W) (s : History × σ) := host a O (0,q.2) s
theorem run {σ : Type} (p : MAC.Params) (A : Machine 1) (R v n t j : ℕ)
    (O : Fin 1 × W → StateT σ PMF W) (x : W) (u : σ) :
    let a := config p A R v n t j
    (machine p A R v n t j).runWith O x u =
      (A.runWith (encryption a O) x ([],u)).map fun z => (candidate n t z.1 z.2.1,z.2.2) := by
  intro a
  rw [machine,compiled O a (core A n) rfl]
  have inner : (fun q : Fin 1 × W => host a O (q.1.castSucc,q.2))=encryption a O := by
    funext q;obtain ⟨i,w⟩ := q;obtain rfl : i=0 := Subsingleton.elim ..;rfl
  have final (w : W) (s : History × σ) : host a O (Fin.last 1,w) s=PMF.pure (candidate n t w s.1,s) := rfl
  rw [core,OutQ.runWith_outQuery _ _ _ _ _ (by rw [inner];exact ThresholdOracleClock.halts _ _ _ _)
    (fun w s z hz => by rw [final,PMF.mem_support_pure_iff] at hz;subst z;exact SealedTagTrialPorts.output ..),
    inner,ThresholdOracleClock.law,PMF.map_bind,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  rw [final,PMF.pure_map];rfl
noncomputable def charge (a : Params) :=
  InlineFwd.fwdFactor0 a.ports (∑ i,(a.ports i).time) (max a.width (2*a.n+2)) (state []).length*
    InlineFwd.wsFactor (state []).length
theorem cost (p : MAC.Params) (A : Machine 1) (R v n t j : ℕ) :
    (machine p A R v n t j).cost≤charge (config p A R v n t j)*((2*n+2+29)*(2*(A.time+2)^2*A.cost)) := by
  let a := config p A R v n t j
  have f : (machine p A R v n t j).cost≤charge a*(core A n).cost := InlineFwd.cost_fwdMachine_le ..
  apply f.trans
  exact Nat.mul_le_mul_left _ ((OutQ.cost_outQuery_le ..).trans (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost A)))
end Foundations.SealedTagTrialDriver
