import Definitions.Def_Foundations_IDNamedOutput
import Definitions.Def_Foundations_IDOriginalTranscript
/-! # Provenance of native nominations under arbitrary live challenge policies
Every accepting response has a matching pair in the actual chronological
log. Consequently an empty nomination is equivalent to an unsuccessful run. -/
namespace Foundations.IDLiveProvenance
open SigabaNeo Cslib IDHostCircuit IDNormalSlot
def valid {h : ℕ} (g : W → W → W → Prop) (l : List (W × IDNamedFork.C h)) : Slot h → Prop
  | .unused => True
  | .pending t c => (t,c)∈l
  | .closed t c z => (t,c)∈l ∧ ∀ w∈z,g t (List.ofFn c) w
def Inv {r h : ℕ} (g : W → W → W → Prop) (s : IDSessionResume.State r h) := ∀ i,valid g s.2 (s.1.1.2 i)
private theorem extend {h} (g : W → W → W → Prop) (l : List (W × IDNamedFork.C h)) (v : Slot h) (w : W × IDNamedFork.C h)
    (ok : valid g l v) : valid g (l++[w]) v := by
  cases v <;> simp_all [valid]
private theorem close {h} (g : W → W → W → Prop) (l : List (W × IDNamedFork.C h)) (v : Slot h) (w : W)
    (ok : valid g l v) : valid g l (finish g v w).2 := by
  cases v with
  | unused => trivial
  | closed => exact ok
  | pending t c =>
    cases e : SchnorrID.finZ w with
    | none => simpa [finish,e] using ok
    | some z => by_cases good : g t (List.ofFn c) z <;> simp_all [finish,e,valid]
theorem step {r h : ℕ} (g : W → W → W → Prop) (ch : Fin 4) (q : W) (s : IDSessionResume.State r h)
    (c : IDNamedFork.C h) (inv : Inv g s) : Inv g (IDSessionResume.next g ch q s c).2 := by
  obtain ⟨⟨⟨b,ss⟩,ts⟩,l⟩ := s
  change ∀ i,valid g l (ss i) at inv
  unfold IDSessionResume.next
  dsimp only
  split
  · exact inv
  split
  · exact inv
  split
  · cases e : IDRepeatedHost.readSlot (r:=r) q with
    | none => exact inv
    | some z =>
      obtain ⟨j,w⟩ := z
      dsimp only
      split
      · cases v : ss j with
        | unused =>
          intro i;by_cases eq : i=j
          · subst i;change valid g (l++[(w,c)]) (Function.update ss j (.pending w c) j);simp [valid]
          · change valid g (l++[(w,c)]) (Function.update ss j (.pending w c) i)
            rw [Function.update_of_ne eq];exact extend _ _ _ _ (inv i)
        | pending | closed => exact inv
      · intro i;by_cases eq : i=j
        · subst i;change valid g l (Function.update ss j (finish g (ss j) w).2 j)
          rw [Function.update_self];exact close _ _ _ _ (inv j)
        · change valid g l (Function.update ss j (finish g (ss j) w).2 i)
          rw [Function.update_of_ne eq];exact inv i
  · exact inv
theorem reachable {r h : ℕ} {τ : Type} (g : W → W → W → Prop) (o : IDSessionKernel.O τ h) (A : Machine 4)
    (x : W) (ts : List W) (t : τ) (v : W × IDSessionResume.State r h × τ)
    (hv : v∈(A.runWith (IDSessionKernel.joint o g) x (IDSessionResume.initial r h ts,t)).support) : Inv g v.2.1 := by
  apply ProbOracleComp.runWith_invariant (IDSessionKernel.joint (r:=r) o g) (fun s => Inv g s.1) _ (A.machine.runOracle A.time x) (IDSessionResume.initial r h ts,t) (fun _ => trivial) v.1 v.2 hv
  intro q s hs w s' hh
  change (w,s')∈(IDSessionKernel.joint o g q s).support at hh
  unfold IDSessionKernel.joint at hh
  split at hh
  · rw [PMF.mem_support_pure_iff] at hh
    have p := congrArg (fun z : W × IDSessionResume.State r h × τ => z.2.1) hh
    change s'.1=_ at p
    rw [p];exact step g q.1 q.2 s.1 _ hs
  · obtain ⟨a,_,e⟩ := (PMF.mem_support_map_iff ..).mp hh
    have p := congrArg (fun z : W × IDSessionResume.State r h × τ => z.2.1) e
    change _=s'.1 at p
    rw [←p];exact step g q.1 q.2 s.1 _ hs
private theorem nonempty (w : W) (ws : List W) : encodeTuple (w::ws)≠[] := by simp [SigabaNeo.Tape.Prog.encodeTuple_cons,Turing.MultiTapeTM.frame]
theorem winner {r h : ℕ} (keep : W → W) (g : W → W → W → Prop) (s : IDSessionResume.State r h) (ok : Inv g s) :
    (IDNamedOutput.pick keep s≠[]) ↔ (IDRepeatedHost.winner (IDNormalHost.project keep s.1.1).2).isSome := by
  cases win : IDRepeatedHost.winner (IDNormalHost.project keep s.1.1).2 with
  | none => simp [IDNamedOutput.pick,win]
  | some i =>
    have hit := List.find?_some (p:=fun j => ((IDNormalHost.project keep s.1.1).2 j).won) win
    have v := ok i
    cases st : s.1.1.2 i with
    | unused => simp [IDNormalHost.project,st,view] at hit
    | pending t c => simp [IDNormalHost.project,st,view,IDDirectBridge.after] at hit
    | closed t c z =>
      cases z with
      | none => simp [IDNormalHost.project,st,view,IDDirectBridge.after] at hit
      | some z =>
        rw [st] at v
        have mem : IDResumeRegisters.entry (t,c)∈s.2.map IDResumeRegisters.entry := List.mem_map_of_mem v.1
        simp [IDNamedOutput.pick,win,st,IDNominate.response,mem,nonempty]
end Foundations.IDLiveProvenance
