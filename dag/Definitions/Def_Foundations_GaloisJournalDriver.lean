import Definitions.Def_Foundations_GaloisJournalPort
import Definitions.Def_Foundations_GaloisTerminalObserver

/-! An encryption caller may use each IV once. Verification accepts only fresh ciphertext records.
All queries and the terminal decision run against one physical block-cipher port. -/
namespace Foundations.GaloisJournalDriver
open SigabaNeo Cslib Turing Tape.Prog EtMR
open GaloisRuntimeStream (W)
open GaloisJournalJob (needle delta)
open GaloisJournalPort (Params result Inv joint)
noncomputable def wrapper (R : ℕ) (A : Machine 2) :=
  let a : Params := ⟨A.time,R⟩
  InlineFwd.fwdMachine a.port A (encodeTuple []) (∑ o,(a.port o).time) R
theorem advance (a : Params) (n : ℕ) (v : Bool) (q ans : W) (xs : List W) (hq : q.length≤a.T)
    (ha : ans.length≤a.R) (hs : Inv a (n+1) xs) :
    Inv a n (result v q ans xs).2 ∧ (result v q ans xs).1.length≤a.R := by
  obtain ⟨len,each⟩ := hs
  unfold result
  split
  · exact ⟨⟨by change xs.length+2*n≤a.H;omega,each⟩,Nat.zero_le _⟩
  · obtain ⟨iv,ad,_,_⟩ := GaloisJournalFields.sizes q
    obtain ⟨tag,ct,_,_⟩ := GaloisJournalFields.sizes ans
    refine ⟨⟨?_,?_⟩,ha⟩
    · cases v <;> simp [delta] <;> omega
    · intro w hw
      rcases List.mem_append.mp hw with h|h
      · cases v <;> simp [delta] at h
        rcases h with rfl|rfl <;> simp [Params.width,GaloisJournalJob.nonce,GaloisJournalJob.entry,GGM.length_encodeTuple'] <;> omega
      · exact each w h
theorem logged {σ : Type} (R : ℕ) (A : Machine 2) (O : Fin 2 × W → StateT σ PMF W) (x : W) (u : σ) :
    let a : Params := ⟨A.time,R⟩
    (wrapper R A).runWith O x u=(A.runWith (joint a O) x ([],u)).map (fun z => (z.1,z.2.2)) := by
  intro a
  apply InlineFwd.runWith_fwdMachine_fuel a.port A _ _ _ O encodeTuple (Inv a)
    (fun n s h => ⟨by have := h.1;omega,h.2⟩) (joint a O)
    (fun o => Finset.single_le_sum (fun i _ => Nat.zero_le ((a.port i).time)) (Finset.mem_univ o))
    (fun n o q s hq hs => GaloisJournalPort.transaction a O o q (n+1) s hq hs) _ [] _ rfl
  · intro n o q xs u hq hs z hz
    obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact advance a n _ q (r.1.take R) xs hq (List.length_take_le ..) hs
  · exact ⟨by simp [a,Params.H],by simp⟩
noncomputable def charge (R : ℕ) (A : Machine 2) :=
  let a : Params := ⟨A.time,R⟩
  InlineFwd.fwdFactor0 a.port (∑ o,(a.port o).time) R (encodeTuple []).length*InlineFwd.wsFactor (encodeTuple []).length
theorem cost (R : ℕ) (A : Machine 2) : (wrapper R A).cost≤charge R A*A.cost := by
  exact InlineFwd.cost_fwdMachine_le ..
noncomputable def R (B L t : ℕ) := max (GaloisStreamSeal.machine B L t).time 1
noncomputable def driver (B L t : ℕ) (A : Machine 1) := wrapper (R B L t) (GaloisTerminalObserver.caller A)
noncomputable def machine (B L t : ℕ) (A : Machine 1) (x : W) := GaloisOnlinePorts.machine B L t (driver B L t A) x
noncomputable def params (B L t : ℕ) (A : Machine 1) (x : W) :=
  GaloisOnlinePorts.params B L t (GaloisOnlinePorts.runSource (driver B L t A) x).time
noncomputable def host (B L t : ℕ) (A : Machine 1) (x : W) (g : W → W) :=
  let a : Params := ⟨(GaloisTerminalObserver.caller A).time,R B L t⟩
  joint a (GaloisOnlinePorts.oracle (params B L t A x) g ((g GaloisReservedFetch.zero).take 128))
noncomputable def game (B L t : ℕ) (A : Machine 1) (x : W) (g : W → W) :=
  let O := host B L t A x g
  ((A.runWith (fun q : Fin 1 × W => O (q.1.castSucc,q.2)) x ([],())).bind (fun z => O (Fin.last 1,z.1) z.2)).map
    (fun z => (z.1,z.2.2))
theorem trial (B L t : ℕ) (A : Machine 1) (x y : W) (g : W → W) :
    (machine B L t A x).runWith (ParallelRuntimeVector.host g) y ()=game B L t A x g := by
  let O := host B L t A x g
  rw [machine,GaloisOnlinePorts.adaptive,driver,logged]
  change ((GaloisTerminalObserver.caller A).runWith O x ([],())).map _=_
  rw [GaloisTerminalObserver.caller,OutQ.runWith_outQuery _ _ O _ _ (ThresholdOracleClock.halts _ _ _ _) (by
    intro q s z hz
    obtain ⟨raw,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    change raw∈((GaloisOnlinePorts.tag _ _ _ _).map (fun w => (w,s.2))).support at hr
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    obtain ⟨tag,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hw
    simp only [result]
    split <;> simp),ThresholdOracleClock.law]
  rfl
noncomputable def budget (B L t : ℕ) (A : Machine 1) (x : W) :=
  GaloisOnlinePorts.charge B L t (driver B L t A) x*(charge (R B L t) (GaloisTerminalObserver.caller A)*(30*(2*(A.time+2)^2*A.cost)))
theorem total (B L t : ℕ) (A : Machine 1) (x : W) : (machine B L t A x).cost≤budget B L t A x := by
  apply (GaloisOnlinePorts.cost ..).trans
  apply Nat.mul_le_mul_left
  exact (cost ..).trans (Nat.mul_le_mul_left _ ((OutQ.cost_outQuery_le ..).trans (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost A))))
theorem security (s k B L t : ℕ) (I : Impl BlockCipher.sig) (hc : BlockCipher.Correct (GaloisBlockIntegrity.params s k) I)
    (hs : BlockCipher.Secure (GaloisBlockIntegrity.params s k) I) (A : Machine 1) (x : W) :
    let experiment := fun g : GaloisBlockQueries.Bits → GaloisBlockQueries.Bits => game B L t A x (SealedTagWideSecurity.guarded g)
    IndistBits s (budget B L t A x) (outputsOne ((GaloisBlockIntegrity.keyed s k I).bind experiment))
      (outputsOne (GaloisBlockIntegrity.permutations.bind experiment)) := by
  intro experiment
  have eq : GaloisObserverCost.view B L t (driver B L t A) x=experiment := by
    funext g
    exact (GaloisOnlinePorts.adaptive B L t (driver B L t A) x [] _).symm.trans (trial B L t A x [] _)
  have h := hs (machine B L t A x)
  obtain ⟨h₀,h₁⟩ := GaloisObserverCost.experiments s k B L t I hc (driver B L t A) x
  rw [machine,h₀,h₁,eq] at h
  apply h.trans
  exact_mod_cast total B L t A x
end Foundations.GaloisJournalDriver
