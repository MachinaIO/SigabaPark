import Definitions.Def_Foundations_SealedTagPadExchange
import Definitions.Def_Foundations_SealedTagTrialSpace
import Definitions.Def_Foundations_SigChallengeIDHostFuel

/-! Inline the real pad lookup and local MAC around every adaptive encryption query.
The fuel invariant ensures that the cap never denies a reachable admitted query. -/
namespace Foundations.SealedTagPadDriver
open SigabaNeo Cslib Turing EtMR NonceRouteWorkspace
open SealedTagOneSignature (History W record wire)
open SealedTagAppendTape (state)
open SealedTagTrialSpace (Safe rowCap historyCap)
open SealedTagPadExchange (Params)
def config (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n T : ℕ) : Params :=
  ⟨p,I,k,T,T+1,historyCap (T+1) (rowCap T (I.machine MAC.Alg.sign).time v n 0),v,n⟩
def width (a : Params) := rowCap a.T (a.I.machine MAC.Alg.sign).time a.v a.n 0
def Inv (a : Params) (z : ℕ) (rs : History) := Safe a.H (width a) a.n rs ∧ rs.length+z≤a.T
noncomputable def bank (a : Params) := padded a.pre a.post
noncomputable def port (a : Params) := a.handler (bank a) (pad_left ..) (pad_right ..)
noncomputable def machine (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n : ℕ) (A : Machine 1) :=
  let a := config p I k v n A.time
  InlineFwd.fwdMachine (fun _ : Fin 1 => port a) A (state []) (port a).time (width a)
noncomputable def joint {σ : Type} (a : Params) (O : Fin 1 × W → StateT σ PMF W) (q : Fin 1 × W) (s : History × σ) :=
  (uniformWord a.v).bind fun iv => (O (0,iv) s.2).bind fun z =>
    (SealedTagPadResponse.outcome a.p a.I a.k (z.1.take a.n) iv q.2 s.1).map fun r => (r.1,r.2,z.2)
theorem advance (a : Params) (H : a.H=a.T+1) (z : ℕ) (m iv pad : W) (rs : History)
    (hm : m.length≤a.T) (hi : iv.length=a.v) (hs : Inv a (z+1) rs) (r : W × History)
    (hr : r∈(SealedTagPadResponse.outcome a.p a.I a.k pad iv m rs).support) :
    Inv a z r.2 ∧ r.1.length≤width a := by
  obtain ⟨⟨hlen,hp,hw,hk⟩,fuel⟩ := hs
  by_cases adm : MAC.IsMsg a.p m
  · simp only [SealedTagPadResponse.outcome,adm,ite_true] at hr
    obtain ⟨tag,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    have len := SealedTagPadExchange.tagLength a m tag ht
    have bound : (wire (record false m tag iv pad)).length≤width a := by
      simp [width,rowCap,wire,record,GGM.length_encodeTuple',OTP.length_xorWord];omega
    refine ⟨⟨⟨by simp;omega,?_,?_,?_⟩,by simp;omega⟩,bound⟩
    · intro row h;rcases List.mem_cons.mp h with rfl|h
      · exact bound
      · exact hp row h
    · intro row h;rcases List.mem_cons.mp h with rfl|h
      · exact bound
      · exact hw row h
    · intro row h;rcases List.mem_cons.mp h with rfl|h
      · simp [record]
      · exact hk row h
  · simp only [SealedTagPadResponse.outcome,adm,ite_false,PMF.mem_support_pure_iff] at hr
    subst r
    exact ⟨⟨⟨hlen,hp,hw,hk⟩,by change rs.length+z≤a.T;omega⟩,Nat.zero_le _⟩
theorem online {σ : Type} (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n : ℕ) (A : Machine 1)
    (O : Fin 1 × W → StateT σ PMF W) (x : W) (u : σ) :
    let a := config p I k v n A.time
    (machine p I k v n A).runWith O x u = (A.runWith (joint a O) x ([],u)).map fun r => (r.1,r.2.2) := by
  intro a
  apply InlineFwd.runWith_fwdMachine_fuel (fun _ : Fin 1 => port a) A _ _ _ O state (Inv a)
    (fun n rs h => ⟨h.1,by have := h.2;omega⟩) (joint a O) (fun _ => le_rfl)
    _ _ [] ⟨SealedTagTrialSpace.empty ..,by simp [a,config]⟩ rfl
  · intro f o m rs hm hs
    have h := SealedTagPadExchange.transaction O a (bank a) (pad_left ..) (pad_right ..) m rs hm
      (SealedTagTrialSpace.space _ _ _ rs hs.1)
    have neq : rs.length≠a.H := by have := hs.2;change rs.length+_≤A.time at this;change rs.length≠A.time+1;omega
    simpa [port,joint,SealedTagTrialCap.message,neq,PMF.map_bind,PMF.map_comp,Function.comp_def] using h
  · intro f o m rs s hm hs r hr
    obtain ⟨iv,hi,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
    obtain ⟨z,hz,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
    obtain ⟨row,hrow,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact advance a rfl f m iv _ rs hm (BitString.length_of_mem_support_uniformList hi) hs row hrow
noncomputable def charge (a : Params) := InlineFwd.fwdFactor0 (fun _ : Fin 1 => port a)
  (port a).time (width a) (state []).length*InlineFwd.wsFactor (state []).length
theorem cost (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n : ℕ) (A : Machine 1) :
    (machine p I k v n A).cost≤charge (config p I k v n A.time)*A.cost := by
  exact InlineFwd.cost_fwdMachine_le ..
end Foundations.SealedTagPadDriver
