import Definitions.Def_Foundations_FDHImageProcessor
import Definitions.Def_Foundations_FDHROM

/-! # Clocked two-channel FDH preimage simulation
The wrapper keeps the original two-channel tape adversary intact. The signing
port returns the admitted root, and the hash port runs the public TDP machine
on that same root. Both host calls observe one shared lazy preimage table.
Full game equality preserves the adversary output and both private and public logs. -/
namespace Foundations.FDHNativeRelay
open SigabaNeo Cslib ROM FDHROM FDHImageProcessor
theorem agree_calls {σ : Type} {n : ℕ} (A : Machine n) (x : List Bool)
    (O O' : Fin n × List Bool → StateT σ PMF (List Bool))
    (h : ∀ q, q.2.length ≤ A.time → O q = O' q) (s : σ) : A.runWith O x s = A.runWith O' x s := by
  have hb := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time x).2
  unfold Machine.runWith ProbOracleComp.runWith OracleComp.runWith
  apply congrFun
  generalize hpr : A.machine.runOracle A.time x = pr at *
  clear hpr
  let O₁ := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) O
  let O₂ := OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) O'
  change OracleComp.interpret O₁ pr = OracleComp.interpret O₂ pr
  induction pr with
  | pure a => rfl
  | liftBind q cont ih =>
    obtain ⟨hq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hb
    change OracleComp.interpret O₁ (OracleComp.query q >>= cont) =
      OracleComp.interpret O₂ (OracleComp.query q >>= cont)
    rw [OracleComp.interpret_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
      OracleComp.interpret_query]
    have he : O₁ q = O₂ q := by cases q with
                               | inl _ => rfl
                               | inr q => exact h q hq
    rw [he]
    exact congrArg _ (funext fun i => ih i (hcont i))


noncomputable def rootHost (h : ROM.Params) (allow : Word → Bool) (q : Fin 2 × Word) : Game Word :=
  if isPublic q then ROM.hash h true q.2
  else if allow q.2 && decide (q.2.length≤h.maxInput) then ROM.hash h false q.2 else fun s => PMF.pure ([],s)

def cap (h : ROM.Params) (pw pk : Word) (T : ℕ) := T+h.outLen+pw.length+pk.length
noncomputable def ports (h : ROM.Params) (pw pk : Word) (M : Machine) (T : ℕ) :
    ThresholdGSFlatRelay.Processors := fun o =>
  let B := cap h pw pk T
  if o=1 then processor M pw pk B h.maxInput else ROMKDF.SlotTape.machine (4*B+2) 0
noncomputable def machine (h : ROM.Params) (pw pk : Word) (M : Machine) (A : Machine 2) :=
  ThresholdGSFlatRelay.machine (ports h pw pk M A.time) A h.outLen

theorem rootSized (h : ROM.Params) (allow : Word → Bool) (q : Fin 2 × Word) (s : State)
    (good : ROMHashImpl.Sized h s) (r : Word × State) (hr : r∈(rootHost h allow q s).support) :
    r.1.length≤h.outLen ∧ ROMHashImpl.Sized h r.2 := by
  have hashSized (b : Bool) (hr : r∈(ROM.hash h b q.2 s).support) : r.1.length≤h.outLen ∧ ROMHashImpl.Sized h r.2 := by
    by_cases len : q.2.length≤h.maxInput
    · have pair := ROMHashImpl.reply_size h b q.2 s len good r hr
      exact And.intro pair.1.le pair.2
    · simp [ROM.hash,len] at hr
      subst r
      cases b <;> exact And.intro (Nat.zero_le _) good
  unfold rootHost at hr
  split at hr
  · exact hashSized true hr
  · split at hr
    · exact hashSized false hr
    · rw [PMF.mem_support_pure_iff] at hr; subst r; exact ⟨Nat.zero_le _,good⟩

def render (h : ROM.Params) (f : Word → Word) (q : Fin 2 × Word) (a : Word) :=
  if isPublic q then (if q.2.length≤h.maxInput then f a else []) else a

theorem view (h : ROM.Params) (allow : Word → Bool) (f : Word → Word) (q : Fin 2 × Word) (s : State) :
    (rootHost h allow q s).map (Prod.map (render h f q) id) = simulated h allow f q s := by
  cases hp : isPublic q
  · have e : Prod.map (render h f q) id = (id : Word × State → _) := by ext x <;> simp [render,hp]
    simp [rootHost,simulated,hp,e,PMF.map_id]
    split <;> rfl
  · have e : render h f q = (fun x => if q.2.length ≤ h.maxInput then f x else []) := by funext x; simp [render,hp]
    simp [rootHost,simulated,e,hp]


theorem full (h : ROM.Params) (allow : Word → Bool) (pw pk : Word) (M : Machine) (f : Word → Word)
    (eval : ∀ a, a.length≤h.outLen → (M.run (encodeTuple [pw,pk,a])).map StreamCipher.dec1=PMF.pure (f a))
    (A : Machine 2) (input : Word) (s : State) (hs : ROMHashImpl.Sized h s) :
    (machine h pw pk M A).runWith (rootHost h allow) input s =
      A.runWith (simulated h allow f) input s := by
  let B := cap h pw pk A.time
  let P := ports h pw pk M A.time
  let O := ThresholdGSFlatRelay.oracle P h.outLen (rootHost h allow)
  let H := fun (q : Fin 2 × Word) (u : State) => if q.2.length≤A.time then O q u else simulated h allow f q u
  have step (q : Fin 2 × Word) (u : State) (good : ROMHashImpl.Sized h u) (hq : q.2.length≤A.time) :
      O q u = simulated h allow f q u := by
    rw [←view]
    unfold O ThresholdGSFlatRelay.oracle
    rw [← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro r hr
    obtain ⟨a,v⟩ := r
    have ha := (rootSized h allow q u good _ hr).1
    change a.length≤h.outLen at ha
    rw [List.take_of_length_le ha]
    have hb : a.length≤B := by dsimp [B,cap];omega
    have ht : q.2.length≤B := by dsimp [B,cap];omega
    by_cases pub : q.1=1
    · simp only [P,ports,pub,ite_true]
      change ((processor M pw pk B h.maxInput).run _).map _ = _
      rw [law M pw pk a q.2 B h.maxInput (by dsimp [B,cap];omega) (by dsimp [B,cap];omega) hb ht]
      by_cases fit : q.2.length≤h.maxInput
      · simp only [fit,ite_true,eval a ha,PMF.pure_map]; simp [render,isPublic,pub,fit]
      · simp [fit,render,isPublic,pub]
        rw [show (fun _ : Word => ([] : Word)) = Function.const Word [] from rfl,PMF.map_const,PMF.pure_map]
    · have len : (encodeTuple [a,q.2]).length≤4*B+2 := by simp [GGM.length_encodeTuple'];omega
      simp [P,ports,pub,B,ROMKDF.SlotTape.law (4*B+2) 0 [a,q.2] len,render,isPublic]
  have keep (q : Fin 2 × Word) (u : State) (good : ROMHashImpl.Sized h u) (a : Word) (z : State)
      (hz : (a,z)∈(simulated h allow f q u).support) : ROMHashImpl.Sized h z := by
    rw [←view] at hz
    obtain ⟨r,hr,hz⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact (Prod.mk.inj hz).2 ▸ (rootSized h allow q u good r hr).2
  have eq := ProbOracleComp.runWith_map_state_of_invariant (simulated h allow f) H id (ROMHashImpl.Sized h)
    keep (by intro q u good;by_cases len : q.2.length≤A.time <;> simp [H,len,step q u good,PMF.map_id] <;> exact PMF.map_id _) (A.machine.runOracle A.time input) s hs
  rw [machine,ThresholdGSFlatRelay.run]
  apply (agree_calls A input O H (fun q hq => funext fun u => by simp [H,hq]) s).trans
  change (A.runWith (simulated h allow f) input s).map id = A.runWith H input s at eq
  rw [PMF.map_id] at eq
  exact eq.symm

end Foundations.FDHNativeRelay
