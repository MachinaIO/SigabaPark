import Definitions.Def_Foundations_VerificationSelectorLocal

/-! Four driver channels share one private journal inside one single-oracle tape machine. -/
set_option maxHeartbeats 950000
namespace Foundations.VerificationSelectorFamily
open SigabaNeo Cslib Turing
open VerificationReplay (W)
open VerificationCapture (wire)
open VerificationDenyTape (history)
open VerificationSelectorState (State enc Inv signNext verifyNext B C D)
open VerificationSigningPacket (dest next reply)
open SigChallengeIDJournalFrame (outer)
open VerificationSelectorExit (value)

noncomputable def family (p : MAC.Params) (T L N R : ℕ) : Fin 4 → Relay.FwdRoutine 12 1 := fun o =>
  if o=0 then VerificationSigningPort.routine p T L (C T L N) (D T L N)
  else if o=1 then VerificationSelectedPort.routine p T N (B T L) (C T L N) (D T L N)
  else VerificationSelectorLocal.routine (decide (o=2)) R (C T L N) (D T L N)
noncomputable def host {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : MAC.Params) (R : ℕ) :
    Fin 4 × W → StateT (State × σ) PMF W := fun (o,q) (s,u) =>
  if o=0 then (O (0,dest p q s.1) u).map fun z => (reply p q z.1 s.1,signNext p q z.1 s,z.2)
  else if o=1 then PMF.pure (VerificationSelectedPort.answer p q s.2 s.1,verifyNext q s,u)
  else PMF.pure (if o=2 then (value s.1).take R else [],s,u)
def outLen (L R : ℕ) := L+R+1
noncomputable def clock (p : MAC.Params) (T L N R : ℕ) := Finset.univ.sup fun i => (family p T L N R i).time
noncomputable def machine (p : MAC.Params) (L N R : ℕ) (A : Machine 4) :=
  InlineFwd.fwdMachine (family p A.time L N R) A (enc (.live N,[])) (clock p A.time L N R) (outLen L R)
attribute [local irreducible] Relay.FwdRuns VerificationSigningPort.routine VerificationSelectedPort.routine VerificationSelectorLocal.routine
theorem realized {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : MAC.Params) (L N R : ℕ)
    (A : Machine 4) (x : W) (u : σ) (limit : ∀ q v,∀ z∈(O (0,q) v).support,z.1.length≤L) :
    (machine p L N R A).runWith O x u =
      (A.runWith (host O p R) x ((.live N,[]),u)).map fun z => (z.1,z.2.2) := by
  let T := A.time
  let joint := host O p R
  have bounds (q : W) (s : State) (h : Inv T L N s) (hq : q.length≤T) :
      q.length≤D T L N := by dsimp [D,C];omega
  have rep (o : Fin 4) (q : W) (s : State) (hq : q.length≤T) (h : Inv T L N s) :
      Relay.FwdRuns O (family p T L N R o) (outer q [] (enc s))
        (fun u => (joint (o,q) (s,u)).map fun z => (outer q z.1 (enc z.2.1),z.2.2)) := by
    obtain ⟨num,wide,hv,hl,hd⟩ := VerificationSelectorState.room h
    have vn := VerificationSelectorState.verify_inv q s h hq
    have sn (t : W) (ht : t.length≤L) := VerificationSelectorState.sign_inv p q t s h hq ht
    have fst (t : W) : (signNext p q t s).1=VerificationCapture.step s.1 true q := rfl
    fin_cases o
    · have sz : (wire (VerificationCapture.step s.1 true q)).length≤C T L N := (VerificationSelectorState.room (sn [] (by simp))).2.2.1
      have r := VerificationSigningPort.native O p T L (C T L N) (D T L N) q (history s.2) s.1 hq hl hv sz hd
        (limit _) (by intro v z hz;rw [VerificationSelectorState.log_next];exact (VerificationSelectorState.room (sn _ (limit _ _ z hz))).2.2.2.1)
      simpa (config:={decide:=true}) [family,joint,host,PMF.map_comp,Function.comp_def,enc,VerificationSelectorState.log_next,fst] using r
    · have r := VerificationSelectedPort.native O p T N (B T L) (C T L N) (D T L N) s.1 q s.2 hq num wide hv
        (VerificationSelectorState.room vn).2.2.1 hl (bounds q s h hq) hd
      simpa (config:={decide:=true}) only [family,Matrix.cons_val_one,Matrix.cons_val_zero,joint,host,ite_false,ite_true,PMF.pure_map,enc,verifyNext] using r
    · exact (by simpa (config:={decide:=true}) [family,joint,host,enc] using VerificationSelectorLocal.native O true R _ _ s.1 q (history s.2) hv hl (bounds q s h hq) hd)
    · exact (by simpa (config:={decide:=true}) [family,joint,host,enc] using VerificationSelectorLocal.native O false R _ _ s.1 q (history s.2) hv hl (bounds q s h hq) hd)
  have stable (o : Fin 4) (q : W) (s : State) (v : σ) (hq : q.length≤T) (h : Inv T L N s)
      (z : W × State × σ) (hz : z∈(joint (o,q) (s,v)).support) : Inv T L N z.2.1 ∧ z.1.length≤outLen L R := by
    simp only [joint,host] at hz
    split at hz
    · obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      have ht := limit _ _ a ha
      exact ⟨VerificationSelectorState.sign_inv p q _ s h hq ht,by unfold reply outLen;split <;> simp_all <;> omega⟩
    · split at hz
      · rw [PMF.mem_support_pure_iff] at hz;subst z
        refine ⟨VerificationSelectorState.verify_inv q s h hq,?_⟩
        cases s.1 with
        | closed => simp [VerificationSelectedPort.answer]
        | live i => cases i <;> simp [VerificationSelectedPort.answer,outLen];split <;> simp [encBit]
      · rw [PMF.mem_support_pure_iff] at hz;subst z
        refine ⟨h,?_⟩;split <;> simp [outLen] <;> omega
  exact InlineFwd.runWith_fwdMachine (family p T L N R) A (enc (.live N,[])) (clock p T L N R) (outLen L R)
    O enc (Inv T L N) joint (fun o => Finset.le_sup (f:=fun j => (family p T L N R j).time) (Finset.mem_univ o)) rep stable (.live N,[])
      (VerificationSelectorState.initial ..) rfl x u

theorem cost (p : MAC.Params) (L N R : ℕ) (A : Machine 4) :
    (machine p L N R A).cost ≤ InlineFwd.fwdFactor0 (family p A.time L N R) (clock p A.time L N R)
      (outLen L R) (enc (.live N,[])).length*InlineFwd.wsFactor (enc (.live N,[])).length*A.cost :=
  InlineFwd.cost_fwdMachine_le ..
end Foundations.VerificationSelectorFamily
