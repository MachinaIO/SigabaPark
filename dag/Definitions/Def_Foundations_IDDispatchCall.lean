import Definitions.Def_Foundations_IDOptionalPort

/-! # Running the four-channel dispatcher and its selected external oracle call
The saved view on the 42-register layout contains the request packet at 40.
The local machine writes its framed decision to 41, which the next phase
copies to the conditional query port. -/
namespace Foundations.IDDispatchCall
open SigabaNeo Cslib Turing EtMR ElGamalM MRoutine CSM.QueryPhase
open SigabaNeo.Tape SigabaNeo.Tape.Prog IDOptionalPort
def copyPort : Prog 42 := .prim (.copy 36 41)
def loaded (v : Store 42) (req : Option W) :=
  Function.update (Function.update v 41 (IDRequestRoute.optionWord req)) 36 (IDRequestRoute.optionWord req)
noncomputable def engine {ops : ℕ} (D : Machine) (op : Fin ops) (lim : ℕ) :=
  (work ops D D (le_refl _) ).seq ((view ops D copyPort).seq (routed D op lim))
def clock (D : Machine) (B lim : ℕ) := machTime D+(timeBoundT copyPort (fun _ => B)+ticks B lim)
def result {ops : ℕ} (D : Machine) (op : Fin ops) (lim : ℕ) (q : W) (v : Store 42) (req : Option W) : Call (n:=nT D) (ops:=ops) :=
  let s := loaded v req
  match req with
  | none => pure (G D q s)
  | some w => effect D op lim q (Function.update s 36 (port lim (some w))) (some w)
theorem runs {ops : ℕ} {τ : Type} (D : Machine) (op : Fin ops) (lim B : ℕ) (q : W) (v : Store 42)
    (req : Option W) (law : D.run (v 40)=PMF.pure (IDRequestRoute.optionWord req))
    (fit : Fits v (fun _ => B)) (dt : D.time≤B) (blank : v 41=[]) (out : v 37=[]) (mark : v 35=[])
    (O : Fin ops × W → StateT τ PMF W) :
    Relay.FwdRuns O (fwdF (engine D op lim) (clock D B lim)) (G D q v)
      (ProbOracleComp.runWith O (result D op lim q v req)) := by
  let d := PKE.HybridRelay.drawLocal D (v 40)
  let z := IDRequestRoute.optionWord req
  have hw := at_work ops D D (le_refl _) q v blank
  have tail := thenSample d (fun r => G D q (Function.update v 41 r))
    (fun _ => result D op lim q v req) hw (m':=(view ops D copyPort).seq (routed D op lim)) (by
      intro r hr
      have support : r∈(D.run (v 40)).support := hr
      have bound := (length_le_time_of_mem D (v 40) r support).trans dt
      rw [law,PMF.mem_support_pure_iff] at support
      subst r
      let s := Function.update v 41 z
      have cp := at_view ops D copyPort (by trivial) (by rfl) B q s (fits_upd fit 41 bound)
      have upd : copyPort.run s=loaded v req := by simp [copyPort,s,loaded,z,run_prim,Prim.apply]
      rw [upd] at cp
      apply thenPure cp
      have h := routed_executes D op lim B q (loaded v req) req (by simp [loaded])
        (fits_upd (fits_upd fit 41 bound) 36 bound) (by simpa [loaded] using out) (by simpa [loaded] using mark)
      cases req <;> exact h)
  have wrapped := fwdRuns_of_sruns O _ _ (P:=fun x => x=G D q v)
    (F:=fun _ => ProbOracleComp.sample d >>= fun _ => result D op lim q v req)
    (by rintro _ rfl;exact tail) _ rfl
  have evalD : ProbComp.eval d = PMF.pure z := law
  simpa only [engine,clock,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_sample,
    evalD,PMF.pure_map,PMF.pure_bind] using wrapped

theorem resources {ops : ℕ} (D : Machine) (op : Fin ops) (lim B : ℕ) :
    let H := fwdF (engine D op lim) (clock D B lim)
    H.time ≤ 30*D.cost^2+2*B+(lim+1)*(2*(B+(lim+1))+5)+4*B+3*lim+24 ∧
      Fintype.card H.State ≤ 20*D.cost^2+60*(lim+1)+80 := by
  have opt := routed_resources D op B lim
  obtain ⟨optT,optS⟩ := opt
  change ticks B lim ≤ _ at optT
  have cp := timeBoundT_le_pcount copyPort (by trivial) (fun _ => B) (fun _ => le_refl B)
  change timeBoundT copyPort _ ≤ 1*(2*(B+1)+5) at cp
  constructor
  · change clock D B lim ≤ _
    unfold clock
    have mt := GGMRoutine.machTime_le' D
    omega
  · rw [states_fwdF] at optS ⊢
    have copyS := DHM.size_le_of_loopFree (show copyPort.LoopFree from trivial)
    change copyPort.size ≤ 60*1 at copyS
    have hm := machStates_le D
    have parts := natCard_machPhase D
    simp only [Nat.card_sum] at parts
    simp only [engine,Nat.card_sum,natCard_prog] 
    omega

theorem dispatcher {ops h : ℕ} {τ : Type} (i : IDRequestRoute.Arg) (marked : Bool) (ch : Fin 4)
    (q : W) (active : Bool) (tag : W) (slots : Fin i.r → IDNormalSlot.Slot h)
    (tagOk : ∃ j : Fin i.r, tag=unary j)
    (cap : (IDRequestRoute.packet q active tag slots).length ≤ i.N)
    (op : Fin ops) (lim B : ℕ) (v : Store 42)
    (packet : v 40=IDRequestRoute.packet q active tag slots) (fit : Fits v (fun _ => B))
    (dt : (((IDRequestRoute.route marked ch).gate i).M).time≤B)
    (blank : v 41=[]) (out : v 37=[]) (mark : v 35=[]) (O : Fin ops × W → StateT τ PMF W) :
    let D := ((IDRequestRoute.route marked ch).gate i).M
    Relay.FwdRuns O (fwdF (engine D op lim) (clock D B lim)) (G D q v)
      (ProbOracleComp.runWith O (result D op lim q v (IDRequestRoute.target marked ch q active tag slots))) := by
  apply runs _ _ _ _ _ _ _ _ fit dt blank out mark O
  rw [packet]
  exact IDRequestRoute.execution i marked ch q active tag slots tagOk cap
end Foundations.IDDispatchCall
