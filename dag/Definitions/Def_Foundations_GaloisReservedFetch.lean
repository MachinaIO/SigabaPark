import Definitions.Def_Foundations_GaloisAdaptiveStream
import Definitions.Def_Foundations_QFetchU

/-! Fetch the hash subkey from the same primitive used for adaptive mask and payload calls. -/
namespace Foundations.GaloisReservedFetch
open SigabaNeo Cslib Turing Tape Tape.Prog
open GaloisRuntimeStream (W)
def copyQuery : Prog 6 := .prim (.copy 5 0)
theorem clean (T : ℕ) : EncodedPRFForward.clean copyQuery id T := by
  intro q h
  rfl
noncomputable def joined (g : W → W) (q : Fin 2 × W) (s : Unit) := PMF.pure (g q.2,s)
noncomputable def merged (A : Machine 2) :=
  let H := EncodedPRFForward.handler copyQuery A.time A.time 128
  InlineFwd.fwdMachine (fun _ : Fin 2 => H) A [] H.time 128
theorem merge (A : Machine 2) (g : W → W) (width : ∀ q,(g q).length≤128) (x : W) :
    (merged A).runWith (ParallelRuntimeVector.host g) x ()=A.runWith (joined g) x () := by
  let O := ParallelRuntimeVector.host g
  let J : Fin 2 × W → StateT (Unit × Unit) PMF W := fun q s => PMF.pure (g q.2,s)
  let H := EncodedPRFForward.handler copyQuery A.time A.time 128
  have h := InlineFwd.runWith_fwdMachine (fun _ : Fin 2 => H) A [] H.time 128 O
    (fun _ : Unit => []) (fun _ => True) J (fun _ => le_rfl) (by
      intro op q s hq hs
      cases s
      have r := EncodedPRFForward.law O copyQuery id A.time A.time 128 trivial rfl (clean _)
        q hq hq (by intro u z hz;change z∈(PMF.pure (g q,u)).support at hz;rw [PMF.mem_support_pure_iff] at hz;subst z;exact width q)
      simpa [O,J,ParallelRuntimeVector.host] using r)
    (by intro op q s t hq hs z hz;rw [PMF.mem_support_pure_iff] at hz;subst z;exact ⟨trivial,width q⟩)
    () trivial rfl x ()
  apply h.trans
  have st := Relay.runWith_stateMap (joined g) J (fun u => ((),u))
    (fun q u => by simp [joined,J]) (A.machine.runOracle A.time x) ()
  unfold Machine.runWith
  rw [st,PMF.map_comp]
  exact PMF.map_id _
def zero : W := List.replicate 128 false
noncomputable def machine (B L : ℕ) (A : Machine 1) := merged (QFetchU.machine zero 128 (GaloisAdaptiveStream.machine B L A))
theorem observer (B L : ℕ) (A : Machine 1) (g : W → W) (width : ∀ q,(g q).length≤128) (x : W) :
    (machine B L A).runWith (ParallelRuntimeVector.host g) x () =
      A.runWith (GaloisAdaptiveStream.host B L g) (g zero) () := by
  rw [machine,merge _ g width,QFetchU.machine_law zero 128 _ _ () (by
    intro z hz;rw [joined,PMF.mem_support_pure_iff] at hz;subst z;exact width _)]
  change (PMF.pure (g zero,())).bind _=_
  rw [PMF.pure_bind]
  exact GaloisAdaptiveStream.adaptive B L A g (g zero)
noncomputable def overhead (B L : ℕ) (A : Machine 1) :=
  let M := QFetchU.machine zero 128 (GaloisAdaptiveStream.machine B L A)
  let H := EncodedPRFForward.handler copyQuery M.time M.time 128
  InlineFwd.fwdFactor0 (fun _ : Fin 2 => H) H.time 128 0*InlineFwd.wsFactor 0*
    QFetchU.factor 1 128 128*GaloisAdaptiveStream.overhead B L A
theorem cost (B L : ℕ) (A : Machine 1) : (machine B L A).cost≤overhead B L A*A.cost := by
  let P := GaloisAdaptiveStream.machine B L A
  let M := QFetchU.machine zero 128 P
  let H := EncodedPRFForward.handler copyQuery M.time M.time 128
  have c : (merged M).cost≤InlineFwd.fwdFactor0 (fun _ : Fin 2 => H) H.time 128 0*InlineFwd.wsFactor 0*M.cost :=
    InlineFwd.cost_fwdMachine_le ..
  have f : M.cost≤QFetchU.factor 1 128 128*P.cost := by simpa only [M,zero,List.length_replicate] using QFetchU.machine_cost zero 128 P
  exact c.trans ((Nat.mul_le_mul_left _ (f.trans (Nat.mul_le_mul_left _ (GaloisAdaptiveStream.resource B L A)))).trans_eq (by unfold overhead;ring))
end Foundations.GaloisReservedFetch
