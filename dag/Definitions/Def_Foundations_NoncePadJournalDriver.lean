import Definitions.Def_Foundations_NoncePadJournalRouter
import Definitions.Def_Foundations_GuardedFallbackMachine

/-! Compile nonce admission and terminal freshness into a one-oracle caller.
The journal is private machine state; the host receives only admitted duplex commands. -/
set_option maxHeartbeats 1200000
namespace Foundations.NoncePadJournalDriver
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing NoncePadJournalJob
open NoncePadJournalRouter (route valid)
def B (T : ℕ) := 12*T+20
def E (T : ℕ) := (2*T+1)*(2*B T+1)+B T+T+1
def S (T H : ℕ) := T+H+1
def Inv (T n : ℕ) (xs : List W) := []∈xs ∧ xs.length+2*n≤2*T+1 ∧ ∀ x∈xs,x.length≤B T
theorem room (T n : ℕ) (xs : List W) (ok : Inv T n xs) : (encodeTuple xs).length≤E T := by
  have go (ys : List W) (hw : ∀ y∈ys,y.length≤B T) : (encodeTuple ys).length≤ys.length*(2*B T+1) := by
    induction ys with
    | nil => simp [encodeTuple_nil]
    | cons y ys ih =>
      have partialLen := ih (fun x hx => hw x (List.mem_cons_of_mem y hx))
      have one := hw y List.mem_cons_self
      rw [encodeTuple_cons,List.length_append,MultiTapeTM.length_frame,List.length_cons,Nat.succ_mul ys.length];omega
  exact (go xs ok.2.2).trans ((Nat.mul_le_mul_right _ (by have := ok.2.1;omega : xs.length≤2*T+1)).trans (by unfold E;omega))

theorem sizes (p : NonceMAC.Params) (T : ℕ) (b : Bool) (q : W) (hq : q.length≤T) :
    let j := route p b q
    j.needle.length≤B T ∧ j.command.length≤B T ∧ (encodeTuple j.delta).length≤B T ∧
      j.delta.length≤2 ∧ ∀ w∈j.delta,w.length≤B T := by
  by_cases ok : ∃ m t v,valid p b q m t v
  · obtain ⟨m,t,v,h⟩ := ok
    rw [NoncePadJournalRouter.valid_route _ _ _ _ _ _ h]
    obtain ⟨_,_,empty,rfl⟩ := h
    cases b <;> (try have et := empty rfl;subst t) <;> simp [job,nonce,pair,B,NoncePadDuplexWire.request,GGM.length_encodeTuple',NoncePadJournalRouter.raw] at * <;> omega
  · simp [NoncePadJournalRouter.invalid_route _ _ _ ok,denied,B,encodeTuple_nil]
noncomputable def packet (p : NonceMAC.Params) (T H : ℕ) (b : Bool) :=
  (Carry.onFirst (NoncePadJournalRouter.machine p T b) (4*E T+4)).andThenLin
    (NoncePadJournalGate.packet (S T H) (E T) (2*T+1))
theorem packet_law (p : NonceMAC.Params) (T H n : ℕ) (b : Bool) (q : W) (xs : List W)
    (hq : q.length≤T) (ok : Inv T n xs) :
    let j := route p b q
    (packet p T H b).run (encodeTuple [q,encodeTuple xs])=PMF.pure
      (if j.needle∈xs then encodeTuple [[],encodeTuple xs] else
        encodeTuple [NMAC.ComparePhase.request j.command (S T H),encodeTuple (j.delta++xs)]) := by
  intro j
  have small : B T≤E T := by unfold E;omega
  have len := room T n xs ok
  obtain ⟨wa,cmd,da,_,_⟩ := sizes p T b q hq
  have front := Carry.run_onFirst (NoncePadJournalRouter.machine p T b) (4*E T+4) q (encodeTuple [encodeTuple xs]) (by
    rw [List.length_append,MultiTapeTM.length_frame,encodeTuple_single,MultiTapeTM.length_frame];unfold E at *;omega)
  rw [NoncePadJournalRouter.law _ _ _ _ hq,PMF.pure_map] at front
  rw [packet,Machine.run_andThenLin,show encodeTuple [q,encodeTuple xs]=MultiTapeTM.frame q++encodeTuple [encodeTuple xs] from rfl,
    front,PMF.pure_bind]
  change (NoncePadJournalGate.packet ..).run (encodeTuple [j.wire,encodeTuple xs])=_
  rw [Job.wire,NoncePadJournalGate.check _ _ _ _ _ _ _ (wa.trans small) (cmd.trans small) (da.trans small) len
    (by have := ok.2.1;omega) (fun w hw => (ok.2.2 w hw).trans small)]
  simp [GGMHM.encodeTuple_append',j]

def castPort {m m' : ℕ} (eq : m=m') (port : Relay.FwdRoutine (m+3) 1) : Relay.FwdRoutine (m'+3) 1 := eq ▸ port
theorem cast_law {σ : Type} {m m' : ℕ} (eq : m=m') (P : Relay.FwdRoutine (m+3) 1)
    (O : Fin 1 × W → StateT σ PMF W) (q w : W) (ans : σ → PMF (W × W × σ))
    (h : Relay.FwdRuns O P (Inline.layout q [] w) (fun u => (ans u).map fun z => (Inline.layout q z.1 z.2.1,z.2.2))) :
    Relay.FwdRuns O (castPort eq P) (Inline.layout q [] w) (fun u => (ans u).map fun z => (Inline.layout q z.1 z.2.1,z.2.2)) := by
  subst m';exact h
theorem width (p : NonceMAC.Params) (T H : ℕ) (b : Bool) :
    42+MRoutine.mTapes (packet p T H b)=42+MRoutine.mTapes (packet p T H false) := by
  simp only [MRoutine.mTapes,packet,Machine.tapes_andThenLin,Carry.tapes_onFirst,
    NoncePadJournalRouter.machine,GlueP.boundedM,SigabaNeo.Tape.XProg.tapes_toMachineB]
noncomputable def family (p : NonceMAC.Params) (T H : ℕ) (o : Fin 3) :
    Relay.FwdRoutine (42+MRoutine.mTapes (packet p T H false)+3) 1 :=
  if o=2 then GuardedExitPort.routine _ false false (E T)
  else castPort (width p T H _) (NoncePadConditionalPort.port (packet p T H (decide (o=0))) (S T H) (E T) (B T))
noncomputable def clock (p : NonceMAC.Params) (T H : ℕ) := Finset.univ.sup fun o => (family p T H o).time
noncomputable def machine (p : NonceMAC.Params) (H : ℕ) (A : Machine 3) :=
  InlineFwd.fwdMachine (family p A.time H) A (encodeTuple [[]]) (clock p A.time H) (S A.time H)
noncomputable def joint {σ : Type} (p : NonceMAC.Params) (O : Fin 1 × W → StateT σ PMF W)
    (q : Fin 3 × W) (s : List W × σ) : PMF (W × List W × σ) :=
  let j := route p (decide (q.1=0)) q.2
  if q.1=2 ∨ j.needle∈s.1 then PMF.pure ([],s)
  else (O (0,j.command) s.2).map fun z => (z.1,j.delta++s.1,z.2)
attribute [local irreducible] NoncePadConditionalPort.port GuardedExitPort.routine Relay.FwdRuns

theorem run {σ : Type} (p : NonceMAC.Params) (H : ℕ) (A : Machine 3) (O G : Fin 1 × W → StateT σ PMF W)
    (same : ∀ b q,q.length≤A.time → (route p b q).needle≠[] →
      O (0,(route p b q).command)=G (0,(route p b q).command))
    (cap : ∀ b q,q.length≤A.time → ∀ u, (route p b q).needle≠[] →
      ∀ z∈(G (0,(route p b q).command) u).support,z.1.length≤H) (x : W) (u : σ) :
    (machine p H A).runWith O x u=(A.runWith (joint p G) x ([[]],u)).map fun z => (z.1,z.2.2) := by
  let T := A.time
  have rep (n : ℕ) (o : Fin 3) (q : W) (xs : List W) (hq : q.length≤T) (ok : Inv T (n+1) xs) :
      Relay.FwdRuns O (family p T H o) (Inline.layout q [] (encodeTuple xs)) (fun v =>
        (joint p G (o,q) (xs,v)).map fun z => (Inline.layout q z.1 (encodeTuple z.2.1),z.2.2)) := by
    by_cases init : o=2
    · subst o
      simpa (config:={decide:=true}) [family,joint,GuardedExitPort.value] using
        GuardedExitPort.native O (42+MRoutine.mTapes (packet p T H false)) false false (E T) q (encodeTuple xs)
          (hq.trans (by unfold E;omega)) (room _ _ _ ok)
    · let j := route p (decide (o=0)) q
      let hit := decide (j.needle∈xs)
      let ys := if hit then xs else j.delta++xs
      obtain ⟨_,cmd,_,count,elts⟩ := sizes p T (decide (o=0)) q hq
      have next : Inv T n ys := by
        by_cases h : j.needle∈xs
        · simpa [ys,hit,h,Inv] using And.intro ok.1 (And.intro (by have := ok.2.1;omega : xs.length+2*n≤2*T+1) ok.2.2)
        · have inc : j.delta.length≤2 := count
          simp only [ys,hit,decide_eq_true_eq,if_neg h]
          exact ⟨List.mem_append_right _ ok.1,by rw [List.length_append];have := ok.2.1;omega,
            fun z hz => (List.mem_append.mp hz).elim (elts z) (ok.2.2 z)⟩
      have hp := packet_law p T H (n+1) (decide (o=0)) q xs hq ok
      have forward := NoncePadConditionalPort.call (packet p T H (decide (o=0))) (S T H) (E T) (B T) O (!hit)
        q (encodeTuple xs) j.command (encodeTuple ys) (hq.trans (by unfold S;omega)) (room _ _ _ ok) cmd (room _ _ _ next)
        (by by_cases h : j.needle∈xs <;> simpa [hit,ys,h,j] using hp) (by
          intro yes v z hz
          have fresh : j.needle∉xs := by simpa [hit] using yes
          have en : j.needle≠[] := fun e => fresh (e ▸ ok.1)
          rw [show O (0,j.command)=G (0,j.command) from same _ _ hq en] at hz
          exact (cap _ _ hq v en _ hz).trans (by unfold S;omega))
      simp only [family,if_neg init]
      let ans := fun v => (joint p G (o,q) (xs,v)).map fun z => (z.1,encodeTuple z.2.1,z.2.2)
      have casted := cast_law (width p T H (decide (o=0))) (NoncePadConditionalPort.port (packet p T H (decide (o=0))) (S T H) (E T) (B T)) O q (encodeTuple xs) ans
      simp only [ans,PMF.map_comp,Function.comp_def] at casted
      apply casted
      by_cases h : j.needle∈xs
      · simpa [init,joint,ys,hit,j,h,PMF.map_comp,Function.comp_def] using forward
      · have en : j.needle≠[] := fun e => h (e ▸ ok.1)
        simpa [init,joint,ys,hit,j,h,same _ _ hq en,PMF.map_comp,Function.comp_def] using forward
  apply InlineFwd.runWith_fwdMachine_fuel _ A _ _ _ O encodeTuple (Inv T) _ (joint p G)
    (fun o => Finset.le_sup (f:=fun i => (family p T H i).time) (Finset.mem_univ o)) rep _ [[]] _ rfl x u
  · intro n xs h;exact ⟨h.1,by have := h.2.1;omega,h.2.2⟩
  · intro n o q xs v hq ok z hz
    unfold joint at hz
    dsimp only at hz
    split at hz
    · rw [PMF.mem_support_pure_iff] at hz;subst z
      exact ⟨⟨ok.1,by change xs.length+2*n≤2*T+1;have := ok.2.1;omega,ok.2.2⟩,by simp⟩
    · rename_i fresh
      obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      obtain ⟨_,_,_,count,each⟩ := sizes p T (decide (o=0)) q hq
      exact ⟨⟨List.mem_append_right _ ok.1,by rw [List.length_append];have := ok.2.1;omega,
        fun z hz => (List.mem_append.mp hz).elim (each z) (ok.2.2 z)⟩,
        (cap _ _ hq v (fun e => fresh (Or.inr (e ▸ ok.1))) _ hw).trans (by unfold S;omega)⟩
  · exact ⟨by simp,by simp [T,Nat.add_comm],by simp [B]⟩

theorem cost (p : NonceMAC.Params) (H : ℕ) (A : Machine 3) :
    (machine p H A).cost≤InlineFwd.fwdFactor0 (family p A.time H) (clock p A.time H)
      (S A.time H) (encodeTuple [[]]).length*InlineFwd.wsFactor (encodeTuple [[]]).length*A.cost :=
  InlineFwd.cost_fwdMachine_le ..
end Foundations.NoncePadJournalDriver
