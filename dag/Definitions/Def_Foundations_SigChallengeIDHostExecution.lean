import Definitions.Def_Foundations_SigChallengeIDPhysicalHost

/-! # The native host game law with the bootstrap and all eight port invariants discharged -/
namespace Foundations.SigChallengeIDHostExecution
open SigabaNeo SigabaNeo.Tape Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDHostState
open SigChallengeIDFirstWitnessTape (retain savedWord)
open SigChallengeIDHostInvariant (setup input finish)
open SigChallengeIDHostDriver (driver ports)
open SigChallengeIDPhysicalHost (family)
open SigChallengeIDFinishPrimitive (entry)

def AcceptBound {U : Type} (O : Fin 2 × W → StateT U PMF W) (N : ℕ) :=
  ∀ c z u,∀ r∈(O (1,encodeTuple [c,z]) u).support,r.1=encBit true → (encodeTuple [c,z]).length≤N
def Safe (N : ℕ) (s : State) := (savedWord s.saved).length≤N
noncomputable def extract {U : Type} (N : ℕ) (_ : W) : StateT (State × U) PMF W :=
  fun s => PMF.pure ((savedWord s.1.saved).take N,s)

theorem safe_step {U : Type} (O : Fin 2 × W → StateT U PMF W) (weak : Bool) (n L N : ℕ)
    (hb : AcceptBound O N) (i : Fin 5) (q : W) (s : State) (u : U) (hs : Safe N s) :
    ∀ r∈(session O weak n L (i,q) (s,u)).support,Safe N r.2.1 := by
  intro r hr
  fin_cases i
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr;exact hs
  · change r∈(prover O n L q s u).support at hr
    dsimp only [prover] at hr
    split at hr
    · obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).1 hr;exact hs
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr;exact hs
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr;exact hs
  · obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).1 hr;exact hs
  · change r∈(verifier O q s u).support at hr
    unfold verifier at hr
    split at hr
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr;exact hs
    · rename_i i c a z he
      obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      change (savedWord (retain ..)).length≤N
      unfold retain
      split
      next h =>
        have yes : x.1=encBit true := by simpa [Bool.beq_eq_decide_eq] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
        exact hb c z u x hx yes
      next => exact hs

theorem safe_ports {U : Type} (O : Fin 2 × W → StateT U PMF W) (weak : Bool) (pw : W) (n L N : ℕ)
    (hb : AcceptBound O N) (i : Fin 8) (q : W) (s : State) (u : U) (hs : Safe N s) :
    ∀ r∈(ports (setup weak) (input pw) (session O weak n L) finish (i,q) (s,u)).support,Safe N r.2.1 := by
  intro r hr
  fin_cases i
  · exact safe_step O weak n L N hb 0 q s u hs r hr
  · exact safe_step O weak n L N hb 1 q s u hs r hr
  · exact safe_step O weak n L N hb 2 q s u hs r hr
  · exact safe_step O weak n L N hb 3 q s u hs r hr
  · exact safe_step O weak n L N hb 4 q s u hs r hr
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr;exact hs
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr;exact hs
  · obtain ⟨_,hx,rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hx;exact Nat.zero_le _

theorem clipped {U : Type} (O : Fin 2 × W → StateT U PMF W) (weak : Bool) (pw : W) (n L N : ℕ)
    (i : Fin 8) (q : W) (s : State) (u : U) (hs : Safe N s) :
    ports (setup weak) (input pw) (session O weak n L) (extract N) (i,q) (s,u)=
    ports (setup weak) (input pw) (session O weak n L) finish (i,q) (s,u) := by
  fin_cases i <;> first | rfl | exact congrArg (fun w => PMF.pure (w,s,u)) (List.take_of_length_le hs)

noncomputable def machine (weak : Bool) (pw : W) (n L R V N : ℕ) (A : Machine 5) :=
  let D := driver A R V N
  let H := family weak pw n L (packetCap D.time n)
  InlineFwd.fwdMachine H D (enc (initial [])) (∑ i,(H i).time) (outputCap pw D.time n L)

set_option maxHeartbeats 2000000 in
theorem run {U : Type} (O : Fin 2 × W → StateT U PMF W) (weak : Bool) (pw : W) (n L R V N : ℕ)
    (A : Machine 5) (x : W) (u : U) (hx : x.length≤V)
    (hk : (encodeTuple [pw,SigChallengeIDBootstrap.key weak x]).length≤R) (hb : AcceptBound O N) :
    (machine weak pw n L R V N A).runWith O x u =
      (A.runWith (session O weak n L) (encodeTuple [pw,SigChallengeIDBootstrap.key weak x])
        (initial (SigChallengeIDBootstrap.key weak x),u)).map fun r => (savedWord r.2.1.saved,r.2.2) := by
  let D := driver A R V N
  let T := D.time
  let H := family weak pw n L (packetCap T n)
  let J := ports (setup weak) (input pw) (session O weak n L) (extract N)
  let I (j : ℕ) (s : State) := Inv T n j s ∧ Safe N s
  have phys j i q s hq (hs : I (j+1) s) := SigChallengeIDPhysicalHost.physical O weak pw n L T j i q s hq hs.1
  have boot : I T (initial []) := ⟨init_inv T n T [] (le_refl _) (Nat.zero_le _),Nat.zero_le _⟩
  have law := InlineFwd.runWith_fwdMachine_fuel H D (enc (initial [])) _ _ O enc I
    (fun j s h => ⟨mono h.1,h.2⟩) J (fun i => Finset.single_le_sum (fun k _ => Nat.zero_le ((H k).time)) (Finset.mem_univ i))
    (fun j i q s hq hs => by
      have hh := phys j i q s hq hs
      dsimp only at hh
      convert hh using 1 <;> try rfl
      funext t;rw [show J (i,q) (s,t)=_ from clipped O weak pw n L N i q s t hs.2])
    (fun j i q s t hq hs r hr => by
      rw [show J (i,q) (s,t)=_ from clipped O weak pw n L N i q s t hs.2] at hr
      have h := SigChallengeIDHostInvariant.all O weak pw n L T j i q s t hq hs.1 r hr
      exact ⟨⟨h.1,safe_ports O weak pw n L N hb i q s t hs.2 r hr⟩,h.2⟩)
    (initial []) boot rfl x u
  refine law.trans ?_
  change ((driver A R V N).runWith (ports _ _ _ _) x (initial [],u)).map _=_
  rw [SigChallengeIDHostDriver.law _ _ _ _ _ _ _ _ _ _ hx (by
    intro t ht;obtain rfl := (PMF.mem_support_pure_iff ..).1 ht;exact hk) (by
    intro w s a ha;obtain rfl := (PMF.mem_support_pure_iff ..).1 ha;exact List.length_take_le ..)]
  simp only [setup,PMF.pure_bind,extract,PMF.map_bind,PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  have h := Split.support_runWith_inv (session O weak n L) (fun t => Safe N t.1)
    (fun ⟨i,q⟩ ⟨s,t⟩ hs => safe_step O weak n L N hb i q s t hs)
    (A.machine.runOracle A.time _) (initial (SigChallengeIDBootstrap.key weak x),u) (Nat.zero_le _) r hr
  change PMF.pure ((savedWord r.2.1.saved).take N,r.2.2)=PMF.pure (savedWord r.2.1.saved,r.2.2)
  rw [List.take_of_length_le h]

end Foundations.SigChallengeIDHostExecution
