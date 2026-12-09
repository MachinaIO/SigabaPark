import Definitions.Def_Foundations_FDHROMSlot

/-! # Charging FDH programming slots to the actual adversary clock

Boneh–Shoup Theorem 13.3. Key generation and signing may use the shared
random oracle internally. Their queries do not spend any of the adversary's
public query budget. Every public call spends at least one clock step,
including malformed and repeated queries. -/
namespace Foundations.FDHPublicClock
open SigabaNeo Cslib ROM

theorem private_hash (h : ROM.Params) (q : Word) (s : State) (a : Word) (t : State)
    (mem : (a,t) ∈ (ROM.hash h false q s).support) : t.publicLog = s.publicLog := by
  unfold ROM.hash at mem
  split at mem
  · obtain ⟨_,_,e⟩ := (PMF.mem_support_map_iff ..).mp mem
    exact congrArg (fun r : Word × State => r.2.publicLog) e.symm
  · rw [PMF.mem_support_pure_iff] at mem
    exact congrArg (fun r : Word × State => r.2.publicLog) mem

theorem private_machine (h : ROM.Params) (A : Machine 1) (input : Word) (s : State)
    (a : Word) (t : State) (mem : (a,t) ∈ (A.runWith (fun q => ROM.hash h false q.2) input s).support) :
    t.publicLog = s.publicLog :=
  ProbOracleComp.runWith_invariant _ (fun st => st.publicLog = s.publicLog)
    (fun q st eq v u hu => (private_hash h q.2 st v u hu).trans eq)
    (A.machine.runOracle A.time input) s rfl a t mem

theorem private_run (h : ROM.Params) {α : Type} {sig : α → AlgSig} (i : ROM.Impl sig)
    (a : α) (pw : Word) (xs : List Word) (s : State) (v : List Word × State)
    (mem : v ∈ (i.run h a pw xs s).support) : v.2.publicLog = s.publicLog := by
  obtain ⟨⟨w,t⟩,ht,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
  exact private_machine h (i.machine a) _ s w t ht

theorem private_sign (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk m : Word) (s : State) (v : Word × State) (mem : v ∈ (ROMSignature.sign h p i sk m s).support) :
    v.2.publicLog = s.publicLog := by
  obtain ⟨⟨xs,t⟩,ht,hv⟩ := (PMF.mem_support_bind_iff ..).mp mem
  change v ∈ (PMF.pure (_,t)).support at hv
  rw [PMF.mem_support_pure_iff] at hv
  subst v
  exact private_run h i _ _ _ _ _ ht

noncomputable def signOracle (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk : Word) (q : Fin 1 × Word) (s : Table × State) : PMF (Word × Table × State) :=
  if Signature.IsMsg p q.2 then
    (ROMSignature.sign h p i sk q.2 s.2).map fun t => (t.1,s.1 ++ [(q.2,t.1)],t.2)
  else PMF.pure ([],s)

theorem public_bound (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk input : Word) (A : Machine 2) (s : Table × State) (r : Word × Table × State)
    (hr : r ∈ (runAdversary h A (ops := 1) (signOracle h p i sk) input s).support) :
    r.2.2.publicLog.length ≤ s.2.publicLog.length + A.time := by
  rcases r with ⟨a,t⟩
  let O : Fin 2 × Word → StateT (Table × State) PMF Word := fun q => Fin.lastCases (liftGame (σ := Table) (ROM.hash h true q.2))
    (fun j => signOracle h p i sk (j,q.2)) q.1
  change (a,t) ∈ (OracleComp.interpret (OracleComp.sumHandler
    (fun n => StateT.lift (σ := Table × State) (ProbComp.unifOracle n)) O)
    (A.machine.runOracle A.time input) s).support at hr
  apply OracleComp.IsCostBounded.measure_le (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1
    _ (fun st : Table × State => st.2.publicLog.length) _ hr
  intro q st z u hu
  cases q with
  | inl k =>
    change (z,u) ∈ (StateT.lift (ProbComp.unifOracle k) st).support at hu
    simp only [StateT.lift,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff,PMF.mem_support_pure_iff,Prod.mk.injEq] at hu
    obtain ⟨_,_,_,rfl⟩ := hu
    simp
  | inr q =>
    obtain ⟨j,w⟩ := q
    revert hu
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro mem
      change (z,u) ∈ (liftGame (σ := Table) (ROM.hash h true w) st).support at mem
      obtain ⟨⟨v,t⟩,ht,e⟩ := (PMF.mem_support_map_iff ..).mp mem
      cases e
      have eq := hash_logged h w st.2 (v,t) ht
      change t.publicLog.length ≤ st.2.publicLog.length+1
      simp [show t.publicLog = _ from eq]
    · intro mem
      simp only [OracleComp.sumHandler,O,Fin.lastCases_castSucc] at mem
      change (z,u) ∈ (signOracle h p i sk (j,w) st).support at mem
      unfold signOracle at mem
      split at mem
      · obtain ⟨⟨v,t⟩,ht,e⟩ := (PMF.mem_support_map_iff ..).mp mem
        cases e
        have eq := private_sign h p i sk w st.2 (v,t) ht
        change t.publicLog.length ≤ st.2.publicLog.length+1
        simp [show t.publicLog = _ from eq]
      · rw [PMF.mem_support_pure_iff] at mem
        cases mem
        simp

theorem clock (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation) (A : Machine 2)
    (r : Signature.Outcome × List Word) (hr : r ∈ (FDHROMSlot.experiment h p i A).support) :
    r.2.length ≤ A.time := by
  obtain ⟨⟨⟨pk,sk⟩,s⟩,hk,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
  obtain ⟨⟨out,t⟩,ht,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
  obtain ⟨⟨keys,u⟩,hu,hs⟩ := (PMF.mem_support_bind_iff ..).mp hk
  change ((pk,sk),s) ∈ (PMF.pure (_,u)).support at hs
  rw [PMF.mem_support_pure_iff] at hs
  have su := (Prod.mk.inj hs).2
  have init := private_run h i _ _ _ _ _ hu
  change u.publicLog = [] at init
  have cap := public_bound h p i sk _ A ([],s) (out,t) ht
  change t.2.publicLog.length ≤ s.publicLog.length + A.time at cap
  rw [su,init,List.length_nil,Nat.zero_add] at cap
  split at hr
  · obtain ⟨v,_,hv⟩ := (PMF.mem_support_bind_iff ..).mp hr
    change r ∈ (PMF.pure (_,t.2.publicLog.reverse)).support at hv
    rw [PMF.mem_support_pure_iff] at hv
    simpa [hv] using cap
  · change r ∈ (PMF.pure (_,t.2.publicLog.reverse)).support at hr
    rw [PMF.mem_support_pure_iff] at hr
    simpa [hr] using cap
end Foundations.FDHPublicClock
