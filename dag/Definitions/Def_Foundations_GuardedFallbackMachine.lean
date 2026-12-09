import Definitions.Def_Foundations_GuardedExitPort
import Definitions.Def_Foundations_SigChallengeIDHostFuel
import Definitions.Def_Foundations_ThresholdOracleDriver

/-! A single one-oracle machine guards an arbitrary caller, including its terminal fallback verdict. -/
set_option maxHeartbeats 1200000
namespace Foundations.GuardedFallbackMachine
open SigabaNeo Cslib Turing
open GuardedPrefixHost (State enc room packet)
open GuardedPrefixHistory (history bit)
open GuardedStateRelay (W)
def B (T : ℕ) (E : Machine) := T+E.time+1
def C (T : ℕ) (E : Machine) := T*(4*B T E+2)+B T E+1
def Inv (T : ℕ) (E : Machine) (n : ℕ) (s : State) := (s.getD []).length+n≤T ∧
  ∀ z∈s.getD [],z.1.length≤B T E ∧ z.2.length≤B T E
theorem space (T : ℕ) (E : Machine) (xs : List (W × W))
    (hs : ∀ z∈xs,z.1.length≤B T E ∧ z.2.length≤B T E) :
    (history xs).length≤xs.length*(4*B T E+2) := by
  induction xs with
  | nil => simp [history,GuardedPrefixHistory.words,SigabaNeo.Tape.Prog.encodeTuple_nil]
  | cons z xs ih =>
    have hi := ih (fun v h => hs v (List.mem_cons_of_mem _ h))
    obtain ⟨hm,hv⟩ := hs z List.mem_cons_self
    change (MultiTapeTM.frame z.1++(MultiTapeTM.frame z.2++history xs)).length≤_
    simp only [List.length_append,MultiTapeTM.length_frame,List.length_cons];rw [Nat.succ_mul xs.length];omega

noncomputable def serve {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (e : W → W) (q : Fin 1 × W) (v : State × σ) :=
  if v.1.isNone || bit q.2 (e q.2) (v.1.getD []) then PMF.pure (([]:W),(none:State),v.2)
  else (O (0,e q.2) v.2).map fun z => (z.1,(some ((q.2,e q.2)::v.1.getD []):State),z.2)
noncomputable def finish {σ : Type} (b : Bool) (q : W) (s : State × σ) : PMF (W × State × σ) :=
  PMF.pure (GuardedExitPort.value true b q (enc s.1),s)
noncomputable def family (E : Machine) (T H : ℕ) (b : Bool) :=
  let P := packet (B T E+1) T (C T E) (T+H) E []
  fun o : Fin 3 => if o=0 then GuardedSilentGame.port (B T E+1) T (C T E) (T+H) E
    else GuardedExitPort.routine (42+MRoutine.mTapes P) (decide (o=1)) b (room (C T E)+1)
noncomputable def clock (E : Machine) (T H : ℕ) (b : Bool) := Finset.univ.sup fun o => (family E T H b o).time
noncomputable def machine (E : Machine) (H : ℕ) (b : Bool) (A : Machine 3) :=
  InlineFwd.fwdMachine (family E A.time H b) A (enc (some [])) (clock E A.time H b) (A.time+H+1)
noncomputable def joint {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (e : W → W) (b : Bool) :=
  ThresholdOracleDriver.oracle (fun _ (s : State × σ) => PMF.pure s) (serve O e) (finish b)

attribute [local irreducible] GuardedExitPort.routine GuardedSilentGame.port Relay.FwdRuns

theorem run {σ : Type} (E : Machine) (H : ℕ) (b : Bool) (A : Machine 3) (e : W → W)
    (eval : ∀ q : W,q.length≤A.time → E.run q=PMF.pure (e q))
    (O : Fin 1 × W → StateT σ PMF W) (out : ∀ q u,∀ z∈(O (0,q) u).support,z.1.length≤H)
    (x : W) (u : σ) : (machine E H b A).runWith O x u =
      (A.runWith (joint O e b) x (some [],u)).map fun z => (z.1,z.2.2) := by
  let T := A.time
  have width (q : W) (hq : q.length≤T) : (e q).length≤E.time := MLoop.length_le_time_of_mem_run _ q _ (by rw [eval _ hq];simp)
  have j0 (q : W) (s : State × σ) : joint O e b (0,q) s=serve O e (0,q) s := rfl
  have j1 (q : W) (s : State × σ) : joint O e b (1,q) s=finish b q s := rfl
  have j2 (q : W) (s : State × σ) : joint O e b (2,q) s=PMF.pure (([]:W),s) := by
    change (PMF.pure s).map (fun z => (([]:W),z))=_;rw [PMF.pure_map]
  have rep (n : ℕ) (o : Fin 3) (q : W) (s : State) (hq : q.length≤T) (hs : Inv T E (n+1) s) :
      Relay.FwdRuns O (family E T H b o) (Inline.layout q [] (enc s)) (fun v =>
        ((joint O e b) (o,q) (s,v)).map fun a => (Inline.layout q a.1 (enc a.2.1),a.2.2)) := by
    have small : (s.getD []).length≤T := by have := hs.1;omega
    have hl := (space T E _ hs.2).trans (Nat.mul_le_mul_right _ small)
    have qc : q.length≤C T E := by unfold C B;omega
    have hc : (enc s).length≤room (C T E)+1 := by
      cases s <;> simp_all [enc,GuardedPacketFrames.log,room,C] <;> omega
    fin_cases o
    · have h := GuardedSilentGame.step O (B T E+1) T (C T E) (T+H) E q (e q) s (eval _ hq) qc (by omega)
        (by have := width q hq;unfold C B;omega) (by unfold C;omega) small
        (fun z hz => ⟨Nat.lt_succ_of_le (hs.2 z hz).1,Nat.lt_succ_of_le (hs.2 z hz).2⟩)
        (fun dest v a ha => (out _ _ _ ha).trans (by omega))
      by_cases stop : (s.isNone || bit q (e q) (s.getD []))=true <;>
        simpa (config:={decide:=true}) [family,j0,serve,stop,
          enc,GuardedPacketFrames.log,PMF.map_comp,Function.comp_def] using h
    · simpa (config:={decide:=true}) [family,j1,finish]
        using GuardedExitPort.native O _ true b _ q (enc s) (by unfold room;omega) hc
    · simpa (config:={decide:=true}) [family,j2,GuardedExitPort.value]
        using GuardedExitPort.native O _ false b _ q (enc s) (by unfold room;omega) hc
  have stable (n : ℕ) (o : Fin 3) (q : W) (s : State) (v : σ) (hq : q.length≤T) (hs : Inv T E (n+1) s)
      (a : W × State × σ) (ha : a∈(joint O e b (o,q) (s,v)).support) : Inv T E n a.2.1 ∧ a.1.length≤T+H+1 := by
    have old : Inv T E n s := ⟨by have := hs.1;omega,hs.2⟩
    fin_cases o
    · change a∈(serve O e (0,q) (s,v)).support at ha
      unfold serve at ha;split at ha
      · rw [PMF.mem_support_pure_iff] at ha;subst a;exact ⟨⟨by have := hs.1;simp;omega,by simp⟩,by simp⟩
      · obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
        refine ⟨⟨by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hs.1,?_⟩,(out _ _ _ hz).trans (by omega)⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|h
        · exact ⟨hq.trans (by unfold B;omega),(width q hq).trans (by unfold B;omega)⟩
        · exact hs.2 _ h
    · change a∈(PMF.pure (GuardedExitPort.value true b q (enc s),s,v)).support at ha
      rw [PMF.mem_support_pure_iff] at ha;subst a;refine ⟨old,?_⟩
      simp only [GuardedExitPort.value,ite_true];split <;> simp_all <;> omega
    · change a∈((PMF.pure (s,v)).map (fun t => (([]:W),t))).support at ha
      rw [PMF.pure_map,PMF.mem_support_pure_iff] at ha;subst a;exact ⟨old,by simp⟩
  apply InlineFwd.runWith_fwdMachine_fuel _ A _ _ _ O enc (Inv T E) _ (joint O e b)
    (fun o => Finset.le_sup (f:=fun j => (family E T H b j).time) (Finset.mem_univ o)) rep stable (some []) _ rfl x u
  · intro n s h;exact ⟨by have := h.1;omega,h.2⟩
  · exact ⟨by simp [T],by simp⟩
end Foundations.GuardedFallbackMachine
