import Definitions.Def_Foundations_SchnorrIDC_SimZero

/-!
# Schnorr identification, eavesdropping: the handler routines of the simulator wrapper

Boneh–Shoup (v0.6), Theorem 19.3 (p. 761). The five forwarding routines `HfS` realizing the joint
oracle `ojS` of `Def_Foundations_SchnorrIDC_SimOracle`, with the transcript law `trS`:

* channel `0`: the transcript routine `zR` (`Def_Foundations_SchnorrIDC_SimZero`) with the machine
  `McS` = Schnorr's simulator machine (`Def_Foundations_Schnorr_Machines`, Sigma parameters
  `pS ℓ = (0, ℓ)`), `F = |frame (ID.paramsWord p)|` (the stored input `(params, vk)` minus its
  first frame is `frame vk`);
* channels `1, 2, 3`: the forwarding routine `fR` (`Def_Foundations_SchnorrIDC_SimFwd`) with
  `(L, K, J) = (0, 1, 0)` setting the flag, `(w, w+1, w+1)`, `(kFin, kFin, kFin+1)`;
* channel `4`: the input routine `iR` with `L = nIn`.

Results: `hruns_S` (the routines realize `ojS P p ℓ trS`), `trS_le` (answers of at most `lAns`
bits) and **`trS_eq`** (`trS (encodeTuple [params, g^α]) = simTr α`, from the simulator machine's
output on well-formed inputs, `run_sim`, as in `SchnorrImpl.law_simulate`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.SchnorrIDR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open DLog

/-! ### The simulator machine's output on well-formed inputs -/

section Sim

open SigabaNeo.Lattices.Algo Foundations.DHM Foundations.SchnorrM Foundations.SchnorrM.SchnorrImpl

theorem run_sim {P : ZpParams} (hv : P.Valid) (p : SigmaProtocol.Params) (t : ℕ)
    (y : (Schnorr.rel P).Y) (c : List Bool) (hc' : c.length = p.chalLen) :
    ((impl P p t).machine SigmaProtocol.Alg.simulate).run
      (encodeTuple [SigmaProtocol.paramsWord (Schnorr.rel P) p, (Schnorr.rel P).encY y, c]) =
    (BitString.uniformList t).map fun u =>
      encodeTuple [Schnorr.grp P (Schnorr.simT P y.val (Schnorr.cval c) (val u % P.q)),
        Schnorr.sc P (val u % P.q)] := by
  have hy : ((Schnorr.rel P).encY y).length = P.width := length_grp _
  rw [m_simulate, run_machB (shape_S P p t), List.take_of_length_le (len_bound p (by
      simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil, Prog.length_frame, hy, hc']; omega))]
  congr 1
  funext u
  simp only [show SigmaProtocol.paramsWord (Schnorr.rel P) p = pw P p from rfl]
  obtain ⟨hB, hC, h1, h2, h11, h12⟩ := setup_S p _ c u hy hc'
  have hyv : val ((Schnorr.rel P).encY y) = y.val := val_grp y.2.1
  rw [out_core_S hv _ hB hC (by rw [h11]; simp [hy, DHImpl.W])
    (by rw [h11, val_append_false, hyv]; exact stmt_lt y hv), h1, h2, h11, h12,
    val_append_false, hyv, sim_value hv y, ← cval_eq_val, ← grp_eq, ← sc_eq]
  simp [Prog.encodeTuple_cons, Prog.encodeTuple_nil]

theorem gen_pow_val {P : ZpParams} (α : ℕ) : (Schnorr.gen P ^ α).val = P.g ^ α % P.p :=
  val_gen_pow α

theorem map_coins' {X : Type} (q t : ℕ) (F : ℕ → X) :
    (BitString.uniformList t).map (fun u => F (val u % q)) = (NumberKit.expSampler q t).map F :=
  DHImpl.map_coins t q F

theorem valid_p_pos {P : ZpParams} (hv : P.Valid) : 0 < P.p ∧ P.p < 2 ^ P.width := by
  have hf := DHImpl.valid_facts hv
  exact ⟨by omega, hf.2.2.2⟩

end Sim

/-! ### The constants -/

section Consts

variable (P : ZpParams) (p : ID.Params) (ℓ t : ℕ)

/-- The Sigma-protocol parameters of the simulator machine: challenges of `ℓ` bits. -/
def pS : SigmaProtocol.Params := ⟨0, ℓ⟩

/-- **The simulator machine.** -/
noncomputable def McS : Machine :=
  (SchnorrM.SchnorrImpl.impl P (pS ℓ) t).machine SigmaProtocol.Alg.simulate

/-- The simulator machine's parameter word. -/
def pwS : List Bool := SigmaProtocol.paramsWord (Schnorr.rel P) (pS ℓ)

/-- The length of the first frame of the stored input. -/
def FS : ℕ := (MultiTapeTM.frame (ID.paramsWord p)).length

/-- The length of an exponent word. -/
def SS : ℕ := (Schnorr.sc P 0).length

/-- The bound of the moves. -/
def NS : ℕ := SchnorrID.nIn P p + SchnorrID.kFin P + P.width + ℓ + 4

/-- The bound of the handler states. -/
def NsS : ℕ := SchnorrID.nIn P p + 2

/-- The bound of the view tapes. -/
noncomputable def BS : ℕ :=
  NsS P p + 2 * NS P p ℓ + 2 * (pwS P ℓ).length + 2 * ℓ + SchnorrID.lAns P ℓ + (McS P ℓ t).time + 10

/-- **The five routines.** -/
noncomputable def HfS : Fin 5 → Relay.FwdRoutine (nT (McS P ℓ t)) 3 := fun o =>
  if o = 0 then zR (McS P ℓ t) ℓ (FS p) (NS P p ℓ) (pwS P ℓ) P.width (SS P) (BS P p ℓ t)
  else if o = 1 then fR (McS P ℓ t) 0 0 1 0 (SchnorrID.lAns P ℓ) (NS P p ℓ) (BS P p ℓ t) true
  else if o = 2 then fR (McS P ℓ t) 1 P.width (P.width + 1) (P.width + 1) (SchnorrID.lAns P ℓ)
    (NS P p ℓ) (BS P p ℓ t) false
  else if o = 3 then fR (McS P ℓ t) 2 (SchnorrID.kFin P) (SchnorrID.kFin P)
    (SchnorrID.kFin P + 1) (SchnorrID.lAns P ℓ) (NS P p ℓ) (BS P p ℓ t) false
  else iR (McS P ℓ t) (SchnorrID.nIn P p) (NS P p ℓ) (BS P p ℓ t)

/-- **The transcript law.** -/
noncomputable def trS (x : List Bool) : PMF (List Bool) :=
  trG (McS P ℓ t) ℓ (FS p) (NS P p ℓ) (pwS P ℓ) P.width (SS P) x

/-- The common clock bound. -/
noncomputable def QS : ℕ :=
  zTime (McS P ℓ t) ℓ (FS p) (NS P p ℓ) (pwS P ℓ) P.width (SS P) (BS P p ℓ t) +
  fTime 0 1 0 (SchnorrID.lAns P ℓ) (NS P p ℓ) (BS P p ℓ t) true +
  fTime P.width (P.width + 1) (P.width + 1) (SchnorrID.lAns P ℓ) (NS P p ℓ) (BS P p ℓ t) false +
  fTime (SchnorrID.kFin P) (SchnorrID.kFin P) (SchnorrID.kFin P + 1) (SchnorrID.lAns P ℓ)
    (NS P p ℓ) (BS P p ℓ t) false +
  iTime (SchnorrID.nIn P p) (NS P p ℓ) (BS P p ℓ t)

theorem hQ_S (o : Fin 5) : (HfS P p ℓ t o).time ≤ QS P p ℓ t := by
  unfold HfS QS
  split_ifs <;> simp [zR, fR, iR, fwdF] <;> omega

end Consts

/-! ### The transcript law -/

section Tr

variable {P : ZpParams} {p : ID.Params} {ℓ t : ℕ}

theorem SS_eq (a : ℕ) : (Schnorr.sc P a).length = SS P := SchnorrID.length_sc_eq a

/-- **Answers of the transcript law have at most `lAns` bits.** -/
theorem trS_le (x : List Bool) : ∀ w ∈ (trS P p ℓ t x).support, w.length ≤ SchnorrID.lAns P ℓ := by
  intro w hw
  simp only [trS, trG, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
  obtain ⟨c, hc, W, -, rfl⟩ := hw
  have hcl : c.length = ℓ := BitString.length_of_mem_support_uniformList hc
  have := length_ansF_le P.width (SS P) c W
  rw [SchnorrID.lAns, ← SS]
  omega

/-- **The transcript law on a well-formed input is the simulated transcript.** -/
theorem trS_eq (hv : P.Valid) (α : ℕ) :
    trS P p ℓ t (encodeTuple [ID.paramsWord p, SchnorrID.vkOf P α]) = SchnorrID.simTr P ℓ t α := by
  obtain ⟨hp0, hpw⟩ := valid_p_pos hv
  let y : (Schnorr.rel P).Y := ⟨P.g ^ α % P.p, lt_trans (Nat.mod_lt _ hp0) hpw, α, rfl⟩
  have hyv : (Schnorr.gen P ^ α).val = y.val := gen_pow_val α
  have hvk : SchnorrID.vkOf P α = (Schnorr.rel P).encY y := by
    rw [SchnorrID.vkOf, hyv]; rfl
  have hY : (SchnorrID.vkOf P α).length = P.width := SchnorrID.length_vkOf α
  have hinp : ∀ c, inp (FS p) (NS P p ℓ) (pwS P ℓ) (encodeTuple [ID.paramsWord p,
      SchnorrID.vkOf P α]) c = encodeTuple [pwS P ℓ, (Schnorr.rel P).encY y, c] := by
    intro c
    have hfv : (MultiTapeTM.frame (SchnorrID.vkOf P α)).length ≤ NS P p ℓ := by
      rw [Prog.length_frame, hY, NS, SchnorrID.nIn_val]; omega
    rw [hvk] at hfv
    simp only [inp, FS, Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.append_nil,
      List.drop_left, List.take_of_length_le hfv, hvk, List.append_assoc]
  simp only [trS, trG, SchnorrID.simTr, hinp]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  have hcl : c.length = ℓ := BitString.length_of_mem_support_uniformList hc
  rw [McS, pwS, run_sim hv (pS ℓ) t y c hcl, PMF.map_comp]
  rw [show ((ansF P.width (SS P) c) ∘ fun u => encodeTuple [Schnorr.grp P (Schnorr.simT P y.val
      (Schnorr.cval c) (SigabaNeo.Lattices.Algo.val u % P.q)), Schnorr.sc P (SigabaNeo.Lattices.Algo.val u % P.q)]) =
      fun u => (fun a => encodeTuple [Schnorr.grp P (Schnorr.simT P (Schnorr.gen P ^ α).val
        (Schnorr.cval c) a), c, Schnorr.sc P a]) (SigabaNeo.Lattices.Algo.val u % P.q) from ?_]
  · exact map_coins' P.q t (fun a => encodeTuple [Schnorr.grp P (Schnorr.simT P
      (Schnorr.gen P ^ α).val (Schnorr.cval c) a), c, Schnorr.sc P a])
  · funext u
    simp only [Function.comp_apply]
    rw [ansF_pair _ _ _ _ _ (SchnorrID.length_grp_width _) (by rw [SS_eq])]
    rw [hyv]

end Tr

end Foundations.SchnorrIDR
