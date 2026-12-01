import Definitions.Def_Foundations_ParallelLivePacket
import Definitions.Def_Foundations_NoncePadCompiler

/-! One native machine samples a private binary multiplier at initialization and preserves it across all masked inner-oracle calls. -/
namespace Foundations.ParallelLiveRelay
open SigabaNeo Cslib Turing ElGamalM EtMR MRoutine
open ParallelLivePacket (W)
def cap (t T : ℕ) := T+t+1
noncomputable def P (M : Machine) (t T H : ℕ) := ParallelLivePacket.packet M (T+H) (cap t T)
noncomputable def ports (M : Machine) (t T H : ℕ) (x : W) (o : Fin 2) :=
  if o=0 then GuardedStateRelay.port (P M t T H) (T+H) (t+1) M.time
  else fwdF (fetchR (P M t T H) t x) (tF t x)
noncomputable def clock (M : Machine) (t T H : ℕ) (x : W) := Finset.univ.sup fun o => (ports M t T H x o).time
noncomputable def machine (M : Machine) (t H : ℕ) (A : Machine 1) (x : W) :=
  let D := Fetch.fetch A
  InlineFwd.fwdMachine (ports M t D.time H x) D [] (clock M t D.time H x) (H+x.length)
noncomputable def tag {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (e : W → W)
    (k : W) (q : Fin 1 × W) (s : σ) := O (0,e (q.2++k)) s
noncomputable def joint {σ : Type} (t : ℕ) (x : W) (O : Fin 1 × W → StateT σ PMF W) (e : W → W)
    (q : Fin 2 × W) (s : Option W × σ) :=
  if q.1=0 then (tag O e (encS s.1).tail (0,q.2) s.2).map fun z => (z.1,s.1,z.2)
  else oj1 t x s.1 s.2

theorem init {σ : Type} (M : Machine) (t : ℕ) (x q : W) (s : Option W) (ok : InvK t s)
    (O : Fin 1 × W → StateT σ PMF W) :
    Relay.FwdRuns O (fwdF (fetchR M t x) (tF t x)) (Inline.layout q [] (encS s))
      (fun u => (oj1 t x s u).map fun z => (Inline.layout q z.1 (encS z.2.1),z.2.2)) := by
  simp only [layout_G]
  have h := fwdRuns_of_sruns O _ _ (srF M t x) _ ⟨q,s,ok,rfl⟩
  simpa only [law_fetch M t x O q s ok] using h

attribute [local irreducible] Relay.FwdRuns GuardedStateRelay.port ParallelLivePacket.packet
theorem run {σ : Type} (M : Machine) (t H : ℕ) (A : Machine 1) (x : W) (e : W → W)
    (eval : ∀ u : W,u.length≤cap t (Fetch.fetch A).time → M.run u=PMF.pure (e u))
    (O : Fin 1 × W → StateT σ PMF W) (width : ∀ q s,∀ z∈(O (0,q) s).support,z.1.length≤H)
    (input : W) (s : σ) :
    (machine M t H A x).runWith O input s=(uniformWord t).bind fun k => A.runWith (tag O e k) x s := by
  let D := Fetch.fetch A
  let T := D.time
  let J := joint t x O e
  have rep (o : Fin 2) (q : W) (k : Option W) (hq : q.length≤T) (ok : InvK t k) :
      Relay.FwdRuns O (ports M t T H x o) (Inline.layout q [] (encS k))
        (fun u => (J (o,q) (k,u)).map fun z => (Inline.layout q z.1 (encS z.2.1),z.2.2)) := by
    have hl := length_encS_le ok
    fin_cases o
    · have ht : (encS k).tail.length≤t := by cases k with
                                              | none => simp [encS]
                                              | some k => simp [encS,ok k rfl]
      have sz : (q++(encS k).tail).length≤cap t T := by simp [cap];omega
      have ev := eval _ sz
      have out := MLoop.length_le_time_of_mem_run M _ (e (q++(encS k).tail)) (by rw [ev];simp)
      have h := GuardedStateRelay.call (P M t T H) (T+H) (t+1) M.time O q (encS k)
        (e (q++(encS k).tail)) (encS k) (by omega) hl out hl
        (ParallelLivePacket.law M _ (cap t T) _ _ _ (by unfold cap;omega) (by unfold cap;omega) ev)
        (fun u z hz => (width _ u z hz).trans (by omega))
      simpa [ports,J,joint,tag,PMF.map_comp,Function.comp_def] using h
    · simpa (config:={decide:=true}) [ports,J,joint] using init (P M t T H) t x q k ok O
  have stable (o : Fin 2) (q : W) (k : Option W) (u : σ) (_ : q.length≤T) (ok : InvK t k)
      (z : W × Option W × σ) (hz : z∈(J (o,q) (k,u)).support) : InvK t z.2.1 ∧ z.1.length≤H+x.length := by
    fin_cases o
    · change z∈((O (0,e (q++(encS k).tail)) u).map (fun a => (a.1,k,a.2))).support at hz
      obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      exact ⟨ok,(width _ _ _ ha).trans (by omega)⟩
    · change z∈(oj1 t x k u).support at hz
      cases k with
      | none =>
        obtain ⟨v,hv,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
        obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
        exact ⟨fun v' eq => by cases eq;exact BitString.length_of_mem_support_uniformList hv,by simp⟩
      | some k =>
        obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
        exact ⟨ok,by simp⟩
  have h := InlineFwd.runWith_fwdMachine (ports M t T H x) D [] (clock M t T H x) (H+x.length) O
    encS (InvK t) J (fun o => Finset.le_sup (f:=fun i => (ports M t T H x i).time) (Finset.mem_univ o))
    rep stable none (fun _ h => by cases h) rfl input s
  refine h.trans ?_
  rw [show D=Fetch.fetch A from rfl,Fetch.runWith_fetch]
  have first : J (1,[]) (none,s)=(uniformWord t).bind fun k => PMF.pure (x,some k,s) := rfl
  rw [first,PMF.bind_bind,PMF.map_bind]
  apply congrArg (PMF.bind _);funext k
  rw [PMF.pure_bind]
  let O' := fun q : Fin 1 × W => J (q.1.castSucc,q.2)
  let embed := fun u : σ => (some k,u)
  have coupled := Relay.runWith_stateMap (tag O e k) O' embed (by
    intro q u
    have zero : q.1.castSucc=(0:Fin 2) := by have eq : q.1=0 := Subsingleton.elim ..;rw [eq];rfl
    simp [O',J,joint,zero,tag,embed,encS]) (A.machine.runOracle A.time x) s
  change ((A.runWith O' x (embed s)).map _)=_
  unfold Machine.runWith
  rw [coupled,PMF.map_comp]
  exact PMF.map_id _
theorem cost (M : Machine) (t H : ℕ) (A : Machine 1) (x : W) :
    let T := (Fetch.fetch A).time
    (machine M t H A x).cost≤(InlineFwd.fwdFactor0 (ports M t T H x) (clock M t T H x) (H+x.length) 0*
      InlineFwd.wsFactor 0)*(111*A.cost) := by
  exact (InlineFwd.cost_fwdMachine_le _ ..).trans (Nat.mul_le_mul_left _ (Fetch.cost_fetch_le A))
end Foundations.ParallelLiveRelay
