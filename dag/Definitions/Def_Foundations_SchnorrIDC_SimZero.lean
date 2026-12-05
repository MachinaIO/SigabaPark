import Definitions.Def_Foundations_SchnorrIDC_SimFwd

/-!
# Schnorr identification, eavesdropping: the transcript routine of the simulator

Boneh–Shoup (v0.6), Theorem 19.3 (p. 761): the impersonator answers the eavesdropper's
transcript requests with `Sim(vk)`. This file builds the generic **transcript routine** (channel
`0` of the joint oracle `ojS`, `Def_Foundations_SchnorrIDC_SimOracle`) for a machine `Mc`
(the simulator machine of `Def_Foundations_Schnorr_Machines` in the application):

1. the input program `pre0` (`Def_Foundations_SchnorrIDC_SimProgs`): `ℓ` fair coins `c` and the
   machine's input `inp x c = frame pw ++ take N (drop F x) ++ frame c` from the stored input `x`;
2. the machine phase `machPhase Mc` (output `W`);
3. the answer program `post0`: `[]` if the state's flag is set, otherwise `ansF c W`.

**`fwdRuns_zR`**: from the store `layout b [] st`, the routine realizes
`(c ← {0,1}^ℓ; W ← Mc.run (inp (tail st) c); layout b (if hd st then [] else ansF c W) st)`,
without querying the host. The transcript law of `ojS` is `trG x = (c ← {0,1}^ℓ;
W ← Mc.run (inp x c); ansF c W)` (`law_zR_encSt`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.SchnorrIDR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR

section Zero

variable (Mc : Machine) (ℓ F N : ℕ) (pw : List Bool) (w S B : ℕ)

noncomputable def zP := liftOps (ops' := 3) (viewPhase Mc (pre0 ℓ F N pw))
noncomputable def zM := liftOps (ops' := 3) (machPhase Mc (eB Mc))
noncomputable def zC := liftOps (ops' := 3) (viewPhase Mc (post0 w S N))

/-- The transcript routine's machine. -/
noncomputable def zMain := ((zP Mc ℓ F N pw).seq (zM Mc)).seq (zC Mc N w S)

/-- Its clock. -/
noncomputable def zTime : ℕ :=
  Prog.timeBoundT (pre0 ℓ F N pw) (ℓB B) + machTime Mc + Prog.timeBoundT (post0 w S N) (ℓB B)

/-- **The transcript routine.** -/
noncomputable def zR : Relay.FwdRoutine (nT Mc) 3 :=
  fwdF (zMain Mc ℓ F N pw w S) (zTime Mc ℓ F N pw w S B)

/-- **The transcript law**: coins, the machine on its input, the answer. -/
noncomputable def trG (x : List Bool) : PMF (List Bool) :=
  (uniformWord ℓ).bind fun c => (Mc.run (inp F N pw x c)).map (ansF w S c)

/-- The predicates of the phases. -/
def Z0 (Ns : ℕ) (s : Fin (nT Mc) → List Bool) : Prop :=
  ∃ b st, st.length ≤ Ns ∧ s = G Mc b (lv [] st)
def Z1 (Ns : ℕ) (s : Fin (nT Mc) → List Bool) : Prop :=
  ∃ b st c, st.length ≤ Ns ∧ c.length = ℓ ∧ s = G Mc b (v0 F N pw st c)
def Z2 (Ns : ℕ) (s : Fin (nT Mc) → List Bool) : Prop :=
  ∃ b st c W, st.length ≤ Ns ∧ c.length = ℓ ∧ W.length ≤ Mc.time ∧
    s = G Mc b (Function.update (v0 F N pw st c) 41 W)

theorem length_inp_le (x c : List Bool) :
    (inp F N pw x c).length ≤ 2 * pw.length + N + 2 * c.length + 2 := by
  simp only [inp, List.length_append, Prog.length_frame]
  have := List.length_take_le N (x.drop F); omega

theorem fits_v0 {Ns : ℕ} {st c : List Bool} (hs : st.length ≤ Ns) (hc : c.length = ℓ)
    (hB : Ns + 2 * pw.length + N + 2 * ℓ + 2 ≤ B) : Fits (v0 F N pw st c) (ℓB B) := by
  intro j
  have := length_inp_le F N pw st.tail c
  simp only [v0, ℓB]
  split_ifs <;> (try simp) <;> omega

variable {Mc ℓ F N pw w S B}

theorem srZP (Ns : ℕ) (hB : Ns ≤ B) :
    SRuns (zP Mc ℓ F N pw) (Prog.timeBoundT (pre0 ℓ F N pw) (ℓB B)) (Z0 Mc Ns)
      (fun s => ProbOracleComp.sample ((embedF (eW Mc) s) <$>
        Prog.denote (pre0 ℓ F N pw) (fun i => s (eW Mc i)))) :=
  ((srunsView Mc _ (wf_pre0 ℓ F N pw) (ℓB B)).lift).mono le_rfl fun s ⟨b, st, hst, hs⟩ => by
    subst hs; rw [G_comp]; exact fits_lv (by simp) (by omega)

theorem srZM (Ns : ℕ) :
    SRuns (zM Mc) (machTime Mc) (Z1 Mc ℓ F N pw Ns)
      (fun s => ProbOracleComp.sample ((fun W => Function.update s (eB Mc (outW Mc)) W) <$>
        Mc.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) Mc.time (s (eB Mc (inW Mc))))) :=
  ((srunsMach Mc (eB Mc)).lift).mono le_rfl fun s ⟨b, st, c, _, _, hs⟩ => by
    subst hs
    intro j hj
    by_cases hjo : j = outW Mc
    · subst hjo
      rw [eB_outW, G_eW]
      simp [v0]
    · exact G_big b _ _ (by rw [eB_other _ j hj hjo]; omega)

theorem srZC (Ns : ℕ) (hB : Ns + 2 * pw.length + N + 2 * ℓ + 2 + Mc.time ≤ B) :
    SRuns (zC Mc N w S) (Prog.timeBoundT (post0 w S N) (ℓB B)) (Z2 Mc ℓ F N pw Ns)
      (fun s => ProbOracleComp.sample ((embedF (eW Mc) s) <$>
        Prog.denote (post0 w S N) (fun i => s (eW Mc i)))) :=
  ((srunsView Mc _ (wf_of_lf _ (lf_post0 w S N)) (ℓB B)).lift).mono le_rfl
    fun s ⟨b, st, c, W, hst, hc, hW, hs⟩ => by
      subst hs; rw [G_comp]
      exact fits_upd (fits_v0 ℓ F N pw B hst hc (by omega)) 41 (by omega)

theorem in_v0 (b st c : List Bool) :
    G Mc b (v0 F N pw st c) (eB Mc (inW Mc)) = inp F N pw st.tail c := by
  rw [eB_inW, G_eW]; simp [v0]

/-- **The transcript routine realizes its law.** -/
theorem fwdRuns_zR {τ : Type} (O' : Fin 3 × List Bool → StateT τ PMF (List Bool)) (Ns : ℕ)
    (hℓ : ℓ ≤ N) (hB : Ns + 2 * pw.length + N + 2 * ℓ + 2 + Mc.time ≤ B) (b st : List Bool)
    (hst : st.length ≤ Ns) :
    Relay.FwdRuns O' (zR Mc ℓ F N pw w S B) (G Mc b (lv [] st))
      (fun u => ((uniformWord ℓ).bind fun c => (Mc.run (inp F N pw st.tail c)).map
        fun W => G Mc b (lv (if hd st then [] else ansF w S c W) st)).map fun s => (s, u)) := by
  have h1 := srZP (Mc := Mc) (ℓ := ℓ) (F := F) (N := N) (pw := pw) (B := B) Ns (by omega)
  have h12 := h1.seq (srZM Ns) fun s hs a ha => by
    obtain ⟨b, st, hst, rfl⟩ := hs
    have h := supp_sample ha
    rw [eval_view, law_pre0 ℓ F N pw st hℓ, PMF.map_comp, PMF.mem_support_map_iff] at h
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨b, st, c, hst, BitString.length_of_mem_support_uniformList hc, rfl⟩
  have h123 := h12.seq (srZC (w := w) (S := S) Ns hB) fun s hs a ha => by
    obtain ⟨b, st, hst, rfl⟩ := hs
    obtain ⟨a', h1', h2'⟩ := supp_bind ha
    have h := supp_sample h1'
    rw [eval_view, law_pre0 ℓ F N pw st hℓ, PMF.map_comp, PMF.mem_support_map_iff] at h
    obtain ⟨c, hc, rfl⟩ := h
    have h2 := supp_sample h2'
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at h2
    obtain ⟨W, hW, rfl⟩ := h2
    simp only [Function.comp_apply]
    rw [eB_outW, update_G]
    exact ⟨b, st, c, W, hst, BitString.length_of_mem_support_uniformList hc,
      length_le_time_of_mem Mc _ W hW, rfl⟩
  have h := fwdRuns_of_sruns O' _ (zTime Mc ℓ F N pw w S B) h123 _ ⟨b, st, hst, rfl⟩
  refine (congrArg (Relay.FwdRuns O' (zR Mc ℓ F N pw w S B) (G Mc b (lv [] st))) ?_).mp h
  funext u
  rw [bind_assoc, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, eval_view,
    law_pre0 ℓ F N pw st hℓ, PMF.map_comp, PMF.map_comp, PMF.bind_map, PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  have hcl : c.length = ℓ := BitString.length_of_mem_support_uniformList hc
  simp only [Function.comp_apply]
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, in_v0, ProbComp.eval_map,
    show ProbComp.eval (Mc.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) Mc.time
      (inp F N pw st.tail c)) = Mc.run (inp F N pw st.tail c) from rfl,
    PMF.map_comp, PMF.bind_map, PMF.map_comp, ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro W hW
  simp only [Function.comp_apply]
  rw [ProbOracleComp.runWith_sample, eB_outW, update_G, eval_viewCF _ (cf_post0 w S N),
    run_post0 w S N _ st c W (by simp [v0]) (by simp [v0]) (by simp [v0]) (by simp [v0])
      (by simp) (by omega), PMF.pure_map]

end Zero

end Foundations.SchnorrIDR
