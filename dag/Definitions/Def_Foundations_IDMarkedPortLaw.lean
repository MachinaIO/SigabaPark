import Definitions.Def_Foundations_IDDispatchResources
import Definitions.Def_Foundations_IDPublicEmbedding
/-! # External state of a marked-slot request
A physical forwarding step at the original channel induces the same external
host state distribution as the public verifier bank. Local verification can
use private coins without changing this marginal. -/
namespace Foundations.IDMarkedPortLaw
open SigabaNeo Cslib IDDispatchCall IDOptionalPort EtMR MRoutine SigabaNeo.Tape
theorem external {τ : Type} {ops : ℕ} (D : Machine) (op : Fin ops) (lim : ℕ) (q : W)
    (v : Store 42) (req : Option W) (O : Fin ops × W → StateT τ PMF W) (t : τ) :
    ((ProbOracleComp.runWith O (result D op lim q v req)) t).map Prod.snd =
      match req with
      | none => PMF.pure t
      | some w => (O (op,w) t).map Prod.snd := by
  cases req <;> simp [result,effect,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure,PMF.map_comp,Function.comp_def]
theorem public_marginal {τ : Type} {r h : ℕ} (D : Machine) (O : Fin 4 × W → StateT τ PMF W) (j : Fin r)
    (p : ID.Params) (I : Impl ID.sig) (vk : W) (ch : Fin 4) (q : W) (active : Bool)
    (ss : IDRepeatedHost.Store r) (slots : Fin r → IDNormalSlot.Slot h) (v : Store 42) (lim : ℕ) (t : τ) :
    ((ProbOracleComp.runWith O (result D ch lim q v (IDRequestRoute.target true ch q active (unary j) slots))) t).map Prod.snd =
      (IDRepeatedHost.publicHost O j p I vk (ch,q) (active,ss,t)).map (fun a => a.2.2.2) := by
  rw [external]
  unfold IDRequestRoute.target IDRepeatedHost.publicHost
  by_cases z : ch=0
  · cases active <;> simp [z,PMF.map_comp,Function.comp_def]
  by_cases start : ch=1
  · simp [z,start,PMF.map_comp,Function.comp_def]
  simp only [if_neg z,if_neg start]
  cases active with
  | false => simp
  | true =>
    cases eq : IDRepeatedHost.readSlot (r:=r) q with
    | none => simp [eq]
    | some a =>
      obtain ⟨k,w⟩ := a
      have idx : unary j=unary k ↔ k=j := by
        constructor
        · intro e;apply Fin.ext;symm;simpa [unary] using congrArg List.length e
        · rintro rfl;rfl
      by_cases sel : k=j
      · subst k
        by_cases openQ : ch=2
        · simp [eq,openQ,PMF.map_comp,Function.comp_def]
        · have last : ch=3 := by omega
          simp [eq,last,PMF.map_comp,Function.comp_def]
      · simp [eq,idx,sel,PMF.map_comp,Function.comp_def]
        exact (PMF.map_const ..).symm
end Foundations.IDMarkedPortLaw
