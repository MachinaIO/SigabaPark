import Definitions.Def_Foundations_IDPrivateProjection
import Definitions.Def_Foundations_SchnorrID_SimNParse
/-! # Local finish behavior on every reachable private slot
The ordinary verifier checks the canonical zero handle. A malformed finish
preserves a live private register, while every successful lookup retires it. -/
namespace Foundations.IDPrivateClose
open SigabaNeo Cslib IDHostCircuit IDPrivateProjection
theorem ignored (p : ID.Params) (I : Impl ID.sig) (vk q : W) (s : ID.GameState)
    (missing : ∀ j z, decodeArgs 2 q=some [j,z] → ∀ n, ID.decodeIndex j=some n →
      s.verifiers.getD n none=none) :
    (IDRepeatedHost.single p I vk [] 5 q s).map report = PMF.pure ([],register s) := by
  simp (config:={decide:=true}) only [IDRepeatedHost.single,ID.oracle,ite_false]
  cases hd : decodeArgs 2 q with
  | none => simp [report]
  | some xs =>
    rcases xs with _ | ⟨j,_ | ⟨z,_ | ⟨a,t⟩⟩⟩
    · simp [report]
    · simp [report]
    · simp only
      cases ix : ID.decodeIndex j with
      | none => simp [report]
      | some n => simp only [missing j z hd n ix,PMF.pure_map,report]
    · simp [report]
theorem invalid (p : ID.Params) (I : Impl ID.sig) (vk q : W) (s : ID.GameState)
    (length : s.verifiers.length≤1) (bad : q≠encodeTuple [[],nth 1 q]) :
    (IDRepeatedHost.single p I vk [] 5 q s).map report = PMF.pure ([],register s) := by
  apply ignored
  intro j z h n ix
  by_cases hn : n=0
  · subst n
    have eq : j=[] := by
      unfold ID.decodeIndex at ix
      split at ix
      · simpa using ix
      · contradiction
    subst j
    have w := (EtM.decodeArgs_some h).2
    exfalso;apply bad
    rw [←w];simp [nth_tuple,List.getD]
  · have lt : s.verifiers.length≤n := by omega
    simp [List.getD,List.getElem?_eq_none lt]
theorem idle (p : ID.Params) (I : Impl ID.sig) (vk q : W) (s : ID.GameState)
    (dead : s.verifiers=[] ∨ s.verifiers=[none]) :
    (IDRepeatedHost.single p I vk [] 5 q s).map report = PMF.pure ([],register s) := by
  apply ignored
  intro j z h n ix
  rcases dead with h|h <;> cases n <;> simp [h,List.getD]
end Foundations.IDPrivateClose
