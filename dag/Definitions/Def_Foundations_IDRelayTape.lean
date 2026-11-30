import Definitions.Def_Foundations_IDRelayLocal
import Definitions.Def_Foundations_SchnorrIDC_SimWrap

/-! # Generic compiled four-to-three-channel identification relay

The input submission stores the public game input once. Channel zero obtains
a fresh sample from an arbitrary simulator machine. The remaining channels
forward to their respective host operations and remember when impersonation
begins. The answer cap is public and must cover all reachable host replies. -/
namespace Foundations.IDRelayTape
open SigabaNeo Cslib Turing SigabaNeo.Tape SigabaNeo.Tape.Prog MRoutine EtMR SchnorrIDR
abbrev W := List Bool
abbrev S := Bool × W
def enc (s : S) := s.1::s.2
def maxWidth (T N : ℕ) := T+N+2
def budget (M : Machine) (T N L : ℕ) := M.time+3*T+2*N+L+5
noncomputable def routines (M : Machine) (T N L : ℕ) : Fin 5 → Relay.FwdRoutine (nT M) 3 :=
  let V := maxWidth T N
  let B := budget M T N L
  ![IDRelayLocal.routine M B, fR M 0 T T T L V B true, fR M 1 T T T L V B false,
    fR M 2 T T T L V B false, iR M N V B]

variable {τ : Type}
abbrev Host (τ : Type) := Fin 3 × W → StateT τ PMF W
noncomputable def forward (O : Host τ) (L : ℕ) (op : Fin 3) (b : W) (s : S) (u : τ) :=
  (O (op,b) u).map fun r => (r.1.take L,((if op=0 then true else s.1,s.2),r.2))
noncomputable def askSim (M : Machine) (s : S) (u : τ) :=
  if s.1 then PMF.pure ([],(s,u)) else (M.run s.2).map fun a => (a,(s,u))
noncomputable def joint (M : Machine) (N L : ℕ) (O : Host τ) (q : Fin 5 × W) (st : S × τ) :=
  ![askSim M st.1 st.2,forward O L 0 q.2 st.1 st.2,forward O L 1 q.2 st.1 st.2,
    forward O L 2 q.2 st.1 st.2,PMF.pure ([],((st.1.1,q.2.take (N+1)),st.2))] q.1

theorem forwarding (M : Machine) (T N L : ℕ) (O : Host τ) (op : Fin 3) (b : W) (s : S)
    (hb : b.length≤T) (hs : s.2.length≤N+1) :
    Relay.FwdRuns O (fR M op T T T L (maxWidth T N) (budget M T N L) (decide (op=0)))
      (Inline.layout b [] (enc s)) (fun u => (forward O L op b s u).map fun r =>
        (Inline.layout b r.1 (enc r.2.1),r.2.2)) := by
  obtain ⟨f,x⟩ := s
  have h := fwdRuns_fR (Mc:=M) (op:=op) (L:=T) (K:=T) (J:=T) (lim:=L) (N:=maxWidth T N)
    (B:=budget M T N L) (sf:=decide (op=0)) O (N+2) (by unfold maxWidth;omega)
    (by unfold budget;omega) (by unfold budget;omega) (by unfold budget;omega) b (f::x) (by simp_all)
  have t : b.take (T+1)=b := List.take_of_length_le (by omega)
  by_cases ho : op=0 <;> simpa [ho,layout_G,enc,forward,PMF.map_comp,Function.comp_def,fLaw,gF,t,hb,List.take_of_length_le hb,SchnorrIDR.stC]
    using h

theorem runs (M : Machine) (T N L : ℕ) (O : Host τ) (o : Fin 5) (b : W) (s : S)
    (hb : b.length≤T) (hs : s.2.length≤N+1) :
    Relay.FwdRuns O (routines M T N L o) (Inline.layout b [] (enc s)) (fun u =>
      (joint M N L O (o,b) (s,u)).map fun r => (Inline.layout b r.1 (enc r.2.1),r.2.2)) := by
  rcases s with ⟨f,x⟩
  fin_cases o
  · have h := IDRelayLocal.law O M (budget M T N L) b (f::x)
      (by simp [budget];simp at hs;omega) (by unfold budget;omega)
    have constant (t : τ) : (M.run x).map (fun _ => (Inline.layout (m:=42+mTapes M) b [] (true::x),t)) = PMF.pure _ := PMF.map_const _ _
    cases f <;> simpa [routines,joint,enc,askSim,hd,PMF.map_comp,Function.comp_def,constant] using h
  · exact forwarding M T N L O 0 b _ hb hs
  · exact forwarding M T N L O 1 b _ hb hs
  · exact forwarding M T N L O 2 b _ hb hs
  · have h := fwdRuns_iR (Mc:=M) (L:=N) (N:=maxWidth T N) (B:=budget M T N L) O (N+2)
      (by unfold budget;omega) (by unfold budget;omega) (by unfold maxWidth;omega) b f x (by simp at *;omega)
    simpa [routines,joint,layout_G,enc] using h

theorem invariant (M : Machine) (N L : ℕ) (O : Host τ) (o : Fin 5) (b : W) (s : S) (u : τ)
    (hs : s.2.length≤N+1) (hm : M.time≤L) :
    ∀ r∈(joint M N L O (o,b) (s,u)).support,r.2.1.2.length≤N+1 ∧ r.1.length≤L := by
  intro r hr
  fin_cases o
  · change r∈(askSim M s u).support at hr
    unfold askSim at hr
    split at hr
    · rw [PMF.mem_support_pure_iff] at hr;subst r;exact ⟨hs,by simp⟩
    · rw [PMF.mem_support_map_iff] at hr;obtain ⟨a,ha,rfl⟩ := hr
      exact ⟨hs,(ElGamalM.length_le_time_of_mem _ _ _ ha).trans hm⟩
  · change r∈(forward O L 0 b s u).support at hr
    rw [forward,PMF.mem_support_map_iff] at hr
    obtain ⟨a,_,rfl⟩ := hr;exact ⟨hs,List.length_take_le ..⟩
  · change r∈(forward O L 1 b s u).support at hr
    rw [forward,PMF.mem_support_map_iff] at hr
    obtain ⟨a,_,rfl⟩ := hr;exact ⟨hs,List.length_take_le ..⟩
  · change r∈(forward O L 2 b s u).support at hr
    rw [forward,PMF.mem_support_map_iff] at hr
    obtain ⟨a,_,rfl⟩ := hr;exact ⟨hs,List.length_take_le ..⟩
  · change r∈(PMF.pure ([],((s.1,b.take (N+1)),u))).support at hr
    rw [PMF.mem_support_pure_iff] at hr;subst r;exact ⟨List.length_take_le ..,by simp⟩

noncomputable def timeCap (M : Machine) (T N L : ℕ) := ∑ o,(routines M T N L o).time
noncomputable def wrapper (M : Machine) (N L : ℕ) (A : Machine 4) : Machine 3 :=
  let A' := InSubmit.submit A N
  InlineFwd.fwdMachine (routines M A'.time N L) A' [false] (timeCap M A'.time N L) L

theorem run_wrapper (M : Machine) (N L : ℕ) (A : Machine 4) (O : Host τ) (x : W) (u : τ)
    (hx : x.length=N) (hm : M.time≤L) :
    (wrapper M N L A).runWith O x u =
      (A.runWith (fun q => joint M N L O (q.1.castSucc,q.2)) x ((false,x),u)).map fun r => (r.1,r.2.2) := by
  let A' := InSubmit.submit A N
  let T := A'.time
  have h := InlineFwd.runWith_fwdMachine (routines M T N L) A' [false] (timeCap M T N L) L O enc
    (fun s => s.2.length≤N+1) (joint M N L O) (fun o => Finset.single_le_sum (f:=fun j => (routines M T N L j).time)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)) (runs M T N L O)
    (fun o b s u _ hs => invariant M N L O o b s u hs hm) (false,[]) (by simp) rfl x u
  rw [wrapper,h,InSubmit.runWith_submit A N _ x hx]
  change ((PMF.pure ([],((false,x.take (N+1)),u))).bind _).map _ = _
  rw [PMF.pure_bind,List.take_of_length_le (by omega : x.length≤N+1)]
end Foundations.IDRelayTape
