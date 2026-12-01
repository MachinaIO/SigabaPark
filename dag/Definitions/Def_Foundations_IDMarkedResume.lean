import Definitions.Def_Foundations_IDNormalizedWrapper
/-! # Local private state for the marked-slot relay
Forwarded requests preserve the entire local verifier bank. Starting the
impersonation phase updates its flag even on subsequent start requests. -/
namespace Foundations.IDMarkedResume
open SigabaNeo Cslib IDHostCircuit
def forwarded {r h : ℕ} (ch : Fin 4) (s : IDSessionResume.State r h) : IDSessionResume.State r h :=
  (((if ch=1 then true else s.1.1.1,s.1.1.2),s.1.2.tail),s.2)
noncomputable def request {r h : ℕ} (j : Fin r) (ch : Fin 4) (q : W) (s : IDSessionResume.State r h) :=
  IDStateRouter.req ch (some j) q s
noncomputable def after {r h : ℕ} (j : Fin r) (g : W → W → W → Prop) (ch : Fin 4) (q : W)
    (s : IDSessionResume.State r h) (recv : W) (c : IDNamedFork.C h) : W × IDSessionResume.State r h :=
  if (request j ch q s).isSome then (recv,forwarded ch s) else IDSessionResume.next g ch q s c
noncomputable def host {τ : Type} {r h : ℕ} (j : Fin r) (g : W → W → W → Prop)
    (O : Fin 4 × W → StateT τ PMF W) (v : Fin 4 × W) (s : IDSessionResume.State r h × τ) :
    PMF (W × IDSessionResume.State r h × τ) :=
  match request j v.1 v.2 s.1 with
  | none => (Probability.PMF.uniformOfFintype (IDNamedFork.C h)).map fun c =>
    let a := IDSessionResume.next g v.1 v.2 s.1 c
    (a.1,a.2,s.2)
  | some w => (O (v.1,w) s.2).map fun a => (a.1,forwarded v.1 s.1,a.2)
theorem preserve {r h : ℕ} (T U : ℕ) (ch : Fin 4) (s : IDSessionResume.State r h) (ok : IDSessionSpace.Inv T U s) :
    IDSessionSpace.Inv T U (forwarded ch s) := by
  refine ⟨ok.rows,ok.hist,ok.count,?_⟩
  change (encodeTuple s.1.2.tail).length≤U
  rw [←IDResumeRegisters.tailStream];exact (HashSignS.length_dropFrame_le _).trans ok.supply
end Foundations.IDMarkedResume
