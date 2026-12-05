import Definitions.Def_Foundations_GaloisObserverCost

/-! A single primitive-channel machine runs an encryption adversary to its time bound, then
tests precisely the terminal ciphertext and tag. Freshness of a proposed ciphertext is a separate predicate. -/
namespace Foundations.GaloisTerminalObserver
open SigabaNeo Cslib GaloisBlockQueries
open GaloisRuntimeStream (W)
open SealedTagWideSecurity (guarded)
noncomputable def caller (A : Machine 1) := OutQ.outQuery (ThresholdOracleClock.machine A) 1
noncomputable def machine (B L t : ℕ) (A : Machine 1) (x : W) := GaloisOnlinePorts.machine B L t (caller A) x
noncomputable def config (B L t : ℕ) (A : Machine 1) (x : W) :=
  GaloisOnlinePorts.params B L t (GaloisOnlinePorts.runSource (caller A) x).time
noncomputable def game (B L t : ℕ) (A : Machine 1) (x : W) (g : W → W) :=
  let a := config B L t A x
  let key := (g GaloisReservedFetch.zero).take 128
  (A.runWith (GaloisOnlineCipher.oracle a g key) x ()).bind (fun z => GaloisOnlinePorts.oracle a g key (1,z.1) z.2)
theorem native (B L t : ℕ) (A : Machine 1) (x y : W) (g : W → W) :
    (machine B L t A x).runWith (ParallelRuntimeVector.host g) y ()=game B L t A x g := by
  rw [machine,GaloisOnlinePorts.adaptive]
  let a := config B L t A x
  let k := (g GaloisReservedFetch.zero).take 128
  let O := GaloisOnlinePorts.oracle a g k
  have data : (fun q : Fin 1 × W => O (q.1.castSucc,q.2))=GaloisOnlineCipher.oracle a g k := by
    funext q;obtain ⟨i,q⟩ := q;obtain rfl : i=0 := Subsingleton.elim ..;rfl
  change (caller A).runWith O x ()=_
  rw [caller,OutQ.runWith_outQuery _ _ _ _ _ (by rw [data];exact ThresholdOracleClock.halts _ _ _ _) (by
    intro q s z hz
    change z∈((GaloisOnlinePorts.tag a g k q).map (fun w => (w,s))).support at hz
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    obtain ⟨actual,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
    exact le_rfl),data,ThresholdOracleClock.law]
  rfl
noncomputable def budget (B L t : ℕ) (A : Machine 1) (x : W) :=
  GaloisOnlinePorts.charge B L t (caller A) x*(30*(2*(A.time+2)^2*A.cost))
theorem cost (B L t : ℕ) (A : Machine 1) (x : W) : (machine B L t A x).cost≤budget B L t A x := by
  apply (GaloisOnlinePorts.cost ..).trans
  exact Nat.mul_le_mul_left _ ((OutQ.cost_outQuery_le ..).trans (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost A)))
theorem security (s k B L t : ℕ) (I : Impl BlockCipher.sig)
    (hc : BlockCipher.Correct (GaloisBlockIntegrity.params s k) I) (hs : BlockCipher.Secure (GaloisBlockIntegrity.params s k) I)
    (A : Machine 1) (x : W) :
    let experiment := fun g : Bits → Bits => game B L t A x (SealedTagWideSecurity.guarded g)
    IndistBits s (budget B L t A x) (outputsOne ((GaloisBlockIntegrity.keyed s k I).bind experiment))
      (outputsOne (GaloisBlockIntegrity.permutations.bind experiment)) := by
  intro experiment
  have e : GaloisObserverCost.view B L t (caller A) x=experiment := by
    funext g
    exact (GaloisOnlinePorts.adaptive B L t (caller A) x [] (SealedTagWideSecurity.guarded g)).symm.trans (native B L t A x [] (SealedTagWideSecurity.guarded g))
  have hb := hs (machine B L t A x)
  obtain ⟨h₀,h₁⟩ := GaloisObserverCost.experiments s k B L t I hc (caller A) x
  rw [machine,h₀,h₁,e] at hb
  apply hb.trans
  exact_mod_cast cost B L t A x
end Foundations.GaloisTerminalObserver
