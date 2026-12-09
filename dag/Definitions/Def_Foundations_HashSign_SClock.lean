import Definitions.Def_Foundations_HaltKit
import Definitions.Def_Foundations_HashSign_SRoutine

/-!
# A clocked copy of a two-channel machine

The output-querying transformer `OutQ.outQuery` (`Def_Foundations_OutQuery`) needs the machine it
wraps to halt within its clock, which an arbitrary adversary need not do. The forwarding inliner
`InlineFwd.fwdMachine` simulates its argument with its own clock and always halts
(`Def_Foundations_HaltKit`). So a machine `A' : Machine 2` is **clocked** by inlining it with
routines that forward each of its channels to the same channel of the host (the forwarding routine
`SchnorrIDR.fR` of `Def_Foundations_SchnorrIDC_SimFwd`, with an unused third host channel):

  `clk A' Tc Li = fwdMachine (clkR Tc Li) A' [] (Qc Tc Li) Li : Machine 3`.

Each routine sends the first `Tc + 1` bits of the query to the host and returns the first `Li` bits
of the answer.

* **`runWith_clk`**: `(clk A' Tc Li).runWith O x t = A'.runWith (cutO Tc Li O) x t`, where `cutO`
  cuts the queries to `Tc + 1` and the answers to `Li` bits (channel `o` of `A'` on channel `o` of
  the host);
* **`halts_clk`**: `clk A' Tc Li` halts within its clock against every oracle;
* **`cost_clk_le`**: `cost (clk A' Tc Li) ≤ clkFactor Tc Li · cost A'`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.HashSignS

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.SchnorrIDR

/-- The view bound of the clock routines. -/
def Bc (T Li : ℕ) : ℕ := 2 * T + 4 + Li

/-- **The forwarding routines** of the clock: channel `o` of `A'` to channel `o` of the host. -/
noncomputable def clkR (T Li : ℕ) : Fin 2 → Relay.FwdRoutine (nT (padM 0)) 3 := fun o =>
  fR (padM 0) o.castSucc T (T + 1) (T + 1) Li (T + 1) (Bc T Li) false

/-- Their clock. -/
noncomputable def Qc (T Li : ℕ) : ℕ := fTime T (T + 1) (T + 1) Li (T + 1) (Bc T Li) false

/-- **The clocked machine.** -/
noncomputable def clk (A' : Machine 2) (Tc Li : ℕ) : Machine 3 :=
  InlineFwd.fwdMachine (clkR Tc Li) A' [] (Qc Tc Li) Li

/-- The host oracle seen by `A'`: queries cut to `T + 1` bits, answers to `Li` bits. -/
noncomputable def cutO {τ : Type} (T Li : ℕ) (O : Fin 3 × List Bool → StateT τ PMF (List Bool)) :
    Fin 2 × List Bool → StateT τ PMF (List Bool) := fun q t =>
  (O (q.1.castSucc, q.2.take (T + 1)) t).map fun r => (r.1.take Li, r.2)

/-- The joint oracle of the clock (trivial handler state). -/
noncomputable def ojC {τ : Type} (T Li : ℕ) (O : Fin 3 × List Bool → StateT τ PMF (List Bool)) :
    Fin 2 × List Bool → StateT (Unit × τ) PMF (List Bool) := fun q st =>
  (cutO T Li O q st.2).map fun r => (r.1, ((), r.2))

theorem fwdRuns_clkR {τ : Type} (T Li : ℕ) (O : Fin 3 × List Bool → StateT τ PMF (List Bool))
    (o : Fin 2) (b : List Bool) :
    Relay.FwdRuns O (clkR T Li o) (Inline.layout b [] ((fun _ : Unit => ([] : List Bool)) ()))
      (fun t => (ojC T Li O (o, b) ((), t)).map
        fun r => (Inline.layout b r.1 ((fun _ : Unit => ([] : List Bool)) r.2.1), r.2.2)) := by
  have h := fwdRuns_fR (Mc := padM 0) (op := o.castSucc) (L := T) (K := T + 1) (J := T + 1)
    (lim := Li) (N := T + 1) (B := Bc T Li) (sf := false) O 0 le_rfl (by omega)
    (by unfold Bc; omega) (by unfold Bc; omega) b [] le_rfl
  rw [layout_G]
  refine (congrArg (Relay.FwdRuns O (clkR T Li o) (G (padM 0) b (lv [] []))) ?_).mp h
  funext u
  unfold fLaw ojC cutO
  have hg : gF (T + 1) (b.take (T + 1)) = true := by
    simp only [gF, decide_eq_true_eq]; exact List.length_take_le _ _
  rw [if_pos hg, List.take_take, min_self, PMF.map_comp, PMF.map_comp]
  congr 1
  funext r
  simp only [Function.comp_apply, SchnorrIDR.stC]
  rw [layout_G]
  rfl

/-- **The clocked machine runs `A'` against the cut host oracle.** -/
theorem runWith_clk (A' : Machine 2) (Tc Li : ℕ) {τ : Type}
    (O : Fin 3 × List Bool → StateT τ PMF (List Bool)) (x : List Bool) (t : τ) :
    (clk A' Tc Li).runWith O x t = A'.runWith (cutO Tc Li O) x t := by
  rw [clk, InlineFwd.runWith_fwdMachine (clkR Tc Li) A' [] (Qc Tc Li) Li O
    (fun _ : Unit => []) (fun _ => True) (ojC Tc Li O) (fun o => le_rfl)
    (fun o b s _ _ => fwdRuns_clkR Tc Li O o b)
    (fun o b s t _ _ r hr => by
      refine ⟨trivial, ?_⟩
      unfold ojC cutO at hr
      rw [PMF.map_comp, PMF.mem_support_map_iff] at hr
      obtain ⟨r', -, rfl⟩ := hr
      exact List.length_take_le _ _)
    () trivial rfl x t]
  have hs := Relay.runWith_stateMap (cutO Tc Li O) (ojC Tc Li O) (fun t => ((), t))
    (fun q s => rfl) (A'.machine.runOracle A'.time x) t
  unfold Machine.runWith
  rw [hs, PMF.map_comp]
  exact PMF.map_id _

/-- **The clocked machine halts within its clock**, against every oracle. -/
theorem halts_clk (A' : Machine 2) (Tc Li : ℕ) {τ : Type}
    (O : Fin 3 × List Bool → StateT τ PMF (List Bool)) (x : List Bool) (t : τ) :
    OutQ.Halts (clk A' Tc Li) O x t :=
  InlineFwd.halts_fwdMachine (clkR Tc Li) A' [] (Qc Tc Li) Li O
    (fun _ : Unit => []) (fun _ => True) (ojC Tc Li O) (fun o => le_rfl)
    (fun o b s _ _ => fwdRuns_clkR Tc Li O o b)
    (fun o b s t _ _ r hr => by
      refine ⟨trivial, ?_⟩
      unfold ojC cutO at hr
      rw [PMF.map_comp, PMF.mem_support_map_iff] at hr
      obtain ⟨r', -, rfl⟩ := hr
      exact List.length_take_le _ _)
    () trivial rfl x t

/-- The cost factor of the clock. -/
noncomputable def clkFactor (T Li : ℕ) : ℕ :=
  InlineFwd.fwdFactor0 (clkR T Li) (Qc T Li) Li 0 * InlineFwd.wsFactor 0

/-- **The cost of the clocked machine.** -/
theorem cost_clk_le (A' : Machine 2) (Tc Li : ℕ) :
    (clk A' Tc Li).cost ≤ clkFactor Tc Li * A'.cost :=
  InlineFwd.cost_fwdMachine_le (clkR Tc Li) A' [] (Qc Tc Li) Li

end Foundations.HashSignS
