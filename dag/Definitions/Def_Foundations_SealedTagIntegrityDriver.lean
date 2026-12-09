import Definitions.Def_Foundations_SealedTagFinalExchange
import Definitions.Def_Foundations_SealedTagPadNative

/-! A full external-pad integrity observer with one terminal lookup and no transcript advice. -/
namespace Foundations.SealedTagIntegrityDriver
open SigabaNeo Cslib Turing Tape.Prog EtMR NonceRouteWorkspace
open SealedTagOneSignature (W History wire)
open SealedTagAppendTape (state)
open SealedTagPadExchange (Params)
open SealedTagPadDriver (width Inv config)
noncomputable def bank (a : Params) (t : ℕ) := padded (SealedTagPadDriver.bank a)
  (padded (SealedTagFinalExchange.P a) (SealedTagFinalExchange.N a t))
noncomputable def ports (a : Params) (t : ℕ) (i : Fin 2) : Relay.FwdRoutine (nT (bank a t)) 1 :=
  if i=0 then a.handler (bank a t) ((pad_left ..).trans (pad_left ..)) ((pad_right ..).trans (pad_left ..))
  else SealedTagFinalExchange.port a t (bank a t) ((pad_left ..).trans (pad_right ..)) ((pad_right ..).trans (pad_right ..))
noncomputable def core (A : Machine 1) := OutQ.outQuery (ThresholdOracleClock.machine A) 1
noncomputable def machine (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t : ℕ) (A : Machine 1) :=
  let V := core A
  let a := config p I k v n V.time
  InlineFwd.fwdMachine (ports a t) V (state []) (∑ i,(ports a t i).time) (max (width a) 1)
noncomputable def last {σ : Type} (a : Params) (t : ℕ) (O : Fin 1 × W → StateT σ PMF W) (q : W) (s : History × σ) :=
  (O (0,GaloisRoundPacket.field q) s.2).bind (fun z =>
    (SealedTagFinalDecision.verdict a.p a.I a.k a.v a.n t q (z.1.take a.n) (s.1.map wire)).map (fun b => ([b],([] : History),z.2)))
noncomputable def host {σ : Type} (a : Params) (t : ℕ) (O : Fin 1 × W → StateT σ PMF W) (q : Fin 2 × W) (s : History × σ) :=
  if q.1=0 then SealedTagPadDriver.joint a O (0,q.2) s else last a t O q.2 s
theorem compiled {σ : Type} (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t : ℕ) (A : Machine 1)
    (O : Fin 1 × W → StateT σ PMF W) (x : W) (u : σ) :
    let V := core A
    let a := config p I k v n V.time
    (machine p I k v n t A).runWith O x u=(V.runWith (host a t O) x ([],u)).map (fun z => (z.1,z.2.2)) := by
  intro V a
  apply InlineFwd.runWith_fwdMachine_fuel (ports a t) V _ _ _ O state (Inv a)
    (fun z rs h => ⟨h.1,by have := h.2;omega⟩) (host a t O)
    (fun o => Finset.single_le_sum (fun i _ => Nat.zero_le ((ports a t i).time)) (Finset.mem_univ o)) _ _ []
    ⟨SealedTagTrialSpace.empty ..,by simp [a,config]⟩ rfl
  · intro z i m rs hm hs
    have room := SealedTagTrialSpace.space _ _ _ rs hs.1
    by_cases e : i=0
    · have h := SealedTagPadExchange.transaction O a (bank a t) ((pad_left ..).trans (pad_left ..))
        ((pad_right ..).trans (pad_left ..)) m rs hm room
      have ne : rs.length≠a.H := by have := hs.2;change rs.length+_≤V.time at this;change rs.length≠V.time+1;omega
      simpa [host,ports,e,SealedTagPadDriver.joint,SealedTagTrialCap.message,ne,PMF.map_bind,PMF.map_comp,Function.comp_def] using h
    · simpa [host,ports,e,last,PMF.map_bind,PMF.map_comp,Function.comp_def] using SealedTagFinalExchange.transaction a O t
        (bank a t) ((pad_left ..).trans (pad_right ..)) ((pad_right ..).trans (pad_right ..)) m rs hm room hs.1.1 hs.1.2.2.1
  · intro f i m rs s hm hs r hr
    by_cases e : i=0
    · simp only [host,e,ite_true] at hr
      obtain ⟨iv,hi,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
      obtain ⟨z,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
      obtain ⟨row,hrow,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      have z := SealedTagPadDriver.advance a rfl f m iv _ rs hm (BitString.length_of_mem_support_uniformList hi) hs row hrow
      exact ⟨z.1,z.2.trans (Nat.le_max_left ..)⟩
    · simp only [host,e,ite_false,last] at hr
      obtain ⟨z,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
      obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact ⟨⟨SealedTagTrialSpace.empty ..,by have := hs.2;change 0+f≤a.T;omega⟩,Nat.le_max_right ..⟩
theorem run {σ : Type} (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t : ℕ) (A : Machine 1)
    (O : Fin 1 × W → StateT σ PMF W) (x : W) (u : σ) :
    let a := config p I k v n (core A).time
    (machine p I k v n t A).runWith O x u=
      ((A.runWith (SealedTagPadDriver.joint a O) x ([],u)).bind (fun z => last a t O z.1 z.2)).map (fun z => (z.1,z.2.2)) := by
  intro a
  rw [compiled]
  have enc : (fun q : Fin 1 × W => host a t O (q.1.castSucc,q.2))=SealedTagPadDriver.joint a O := by
    funext q;obtain ⟨i,q⟩ := q;obtain rfl : i=0 := Subsingleton.elim ..;rfl
  change ((core A).runWith (host a t O) x ([],u)).map _=_
  rw [core,OutQ.runWith_outQuery _ _ _ _ _ (by rw [enc];exact ThresholdOracleClock.halts _ _ _ _) (by
    intro q s z hz
    change z∈(last a t O q s).support at hz
    obtain ⟨r,_,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz;exact le_rfl),enc,ThresholdOracleClock.law]
  rfl
noncomputable def charge (a : Params) (t : ℕ) := InlineFwd.fwdFactor0 (ports a t) (∑ i,(ports a t i).time)
  (max (width a) 1) (state []).length*InlineFwd.wsFactor (state []).length
theorem cost (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t : ℕ) (A : Machine 1) :
    (machine p I k v n t A).cost≤charge (config p I k v n (core A).time) t*(30*(2*(A.time+2)^2*A.cost)) := by
  apply (InlineFwd.cost_fwdMachine_le ..).trans
  exact Nat.mul_le_mul_left _ ((OutQ.cost_outQuery_le ..).trans (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost A)))
end Foundations.SealedTagIntegrityDriver
