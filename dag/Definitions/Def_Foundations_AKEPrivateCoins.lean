import Definitions.Def_Foundations_AKEFinishedCertificate
import CslibFrontier.Languages.Probabilistic.BitString

/-! # Private random sampling for the external-CA reduction
Every local sampler on the AKE1 session path is realized using ordinary
probabilistic programs. This includes all primitive machine runs, honest
nonces, session keys, and the effective-key delivery. Only CA signing will
be passed to the outer oracle.
-/
namespace Foundations.AKEPrivateCoins
open SigabaNeo Cslib AKEPartner AKEExperiment AKEOneFlows AKEOneSessions AKECAOracle AKECAInteraction

def Local {α : Type} (D : PMF α) := ∃ p : ProbComp α, p.eval=D

theorem ret {α : Type} (x : α) : Local (PMF.pure x) := ⟨pure x,ProbComp.eval_pure x⟩

theorem bind {α β : Type} {D : PMF α} {K : α → PMF β} (a : Local D) (b : ∀ x,Local (K x)) :
    Local (D.bind K) := by
  classical
  obtain ⟨p,rfl⟩ := a
  refine ⟨p >>= fun x => Classical.choose (b x),?_⟩
  simp [ProbComp.eval_bind,fun x => Classical.choose_spec (b x)]

theorem map {α β : Type} {D : PMF α} (a : Local D) (f : α → β) : Local (D.map f) := by
  obtain ⟨p,rfl⟩ := a
  exact ⟨f <$> p,ProbComp.eval_map ..⟩

theorem uniform (n : ℕ) : Local (uniformWord n) := ⟨BitString.sampleList n,BitString.eval_sampleList n⟩

theorem machine (M : Machine) (w : W) : Local (M.run w) :=
  ⟨M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time w,rfl⟩

theorem one {Alg : Type} {sig : Alg → AlgSig} (I : Impl sig) (a : Alg) (pw : W) (args : List W) :
    Local (out1 I a pw args) :=
  map (map (machine (I.machine a) _) _) _

theorem two {Alg : Type} {sig : Alg → AlgSig} (I : Impl sig) (a : Alg) (pw : W) (args : List W) :
    Local (out2 I a pw args) :=
  map (map (machine (I.machine a) _) _) _

theorem responds (g : Config) (pk sk nonce : W) (u v : Cert) : Local (respond g pk sk nonce u v) := by
  unfold respond
  apply bind (one ..);intro b;split
  · apply bind (uniform _);intro k;apply bind (one ..);intro c;exact map (one ..) _
  · apply ret

theorem accepts (g : Config) (pk sk nonce id : W) (r : Reply) : Local (accept g pk sk nonce id r) := by
  unfold accept
  apply bind (one ..);intro b;split
  · apply bind (one ..);intro v;split
    · exact map (one ..) _
    · apply ret
  · apply ret

theorem deliverable (g : Config) (n : ℕ) (s : State) (i : ℕ) (st : Instance) (w : W) :
    Local (deliverTo g n s i st w) := by
  unfold deliverTo
  repeat' first | apply ret | apply map (uniform _) | apply bind (responds ..) | apply bind (accepts ..) | intro x | split

theorem ordinary (g : Config) (n : ℕ) (q : Fin 7 × W) (s : State) (n₀ : q.1≠0) (n₁ : q.1≠1) :
    Local (step g n q s) := by
  simp only [step,n₀,n₁,ite_false]
  repeat' first | apply ret | apply deliverable | split | unfold openSession

theorem effective_key (n : ℕ) (m : Mode) (e : Exposure) (log : List Record) (i : Finish) (now : ℕ) (cls : AKEPartner.Class) :
    Local (effective (uniformWord n) m e log i now cls) := by
  unfold effective
  repeat' first | apply ret | apply map (uniform _) | split

noncomputable def sample {α : Type} {D : PMF α} (h : Local D) := Classical.choose h
theorem samples {α : Type} {D : PMF α} (h : Local D) : (sample h).eval=D := Classical.choose_spec h

end Foundations.AKEPrivateCoins
