import Definitions.Def_Foundations_ThresholdGapMultiOpening
import Definitions.Def_Foundations_ThresholdReductionSetupTape
import Definitions.Def_Foundations_PrimeShamirTapeSchemes

/-! Independent executions of the bounded-coin Shamir dealer for many
challenge slots. An adaptive observer can interleave openings across slots;
the statistical error charges the dealer coins once per slot. -/
namespace Foundations.ThresholdGapMultiTape
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Probability Cslib.Probability.PMF
open Cslib.Crypto.Protocols.SecretSharing PrimeShamirTapeSchemes ThresholdGapMultiOpening
open scoped ENNReal
variable {q N D : ℕ} [Fact q.Prime]

theorem product_error {X : Type} [Fintype X] (μ ν : PMF X) (ε : ℝ≥0∞)
    (h : CloseTo μ ν ε) (d : ℕ) : CloseTo (pi (fun _ : Fin d => μ)) (pi (fun _ : Fin d => ν)) (d*ε) := by
  induction d with
  | zero =>
    have e : pi (fun _ : Fin 0 => μ)=pi (fun _ : Fin 0 => ν) := congrArg pi (funext Fin.elim0)
    intro E; simp [e]
  | succ d ih =>
    rw [pi_fin_succ,pi_fin_succ]
    have H := h.bind (f:=fun a => (pi (fun _ : Fin d => μ)).map (Fin.cons (α:=fun _ : Fin (d+1) => X) a))
      (g:=fun a => (pi (fun _ : Fin d => ν)).map (Fin.cons (α:=fun _ : Fin (d+1) => X) a)) (δ:=d*ε) (fun a _ => ih.map (Fin.cons (α:=fun _ : Fin (d+1) => X) a))
    simpa only [Nat.cast_succ,add_mul,one_mul,add_comm] using H

noncomputable def table (p : Shamir.Params (ZMod q) (Fin N)) (w b : ℕ) (s : ZMod q) :=
  ((sharing w b (shamirRow p)).run (toBits w s.val)).map (LinearSigma.unpack q w N)

noncomputable def run (p : Shamir.Params (ZMod q) (Fin N)) (w b r : ℕ) (s : Fin D → ZMod q)
    (next : Log (Fin D × Fin N) (ZMod q) → Fin D × Fin N) :=
  (pi (fun d => table p w b (s d))).map fun f => walk (legal p.threshold) next (fun x => f x.1 x.2) r

theorem side (p : Shamir.Params (ZMod q) (Fin N)) (w b r : ℕ) (hw : 2*q≤2^w) (s : Fin D → ZMod q)
    (next : Log (Fin D × Fin N) (ZMod q) → Fin D × Fin N) :
    CloseTo (run p w b r s next) (game p s next r) (D*(p.threshold*((q:ℝ≥0∞)/2^b))) := by
  let μ := LinearSigma.draws q b p.threshold
  let U := uniformOfFintype (Shamir.Randomness p)
  let F := fun (d : Fin D) (x : Shamir.Randomness p) => Shamir.share p x (s d)
  have coord (d : Fin D) : table p w b (s d)=μ.map (F d) := by
    rw [table,sharing_law hw,PMF.map_comp]
    apply congrArg (fun f => μ.map f)
    funext x
    simp [Function.comp_def,shamir_eval,unpack_pack (by omega : q≤2^w),F]
  have eq : (fun d => table p w b (s d))=fun d => μ.map (F d) := funext coord
  rw [run,eq,pi_map,PMF.map_comp]
  exact (product_error μ U _ (ThresholdReductionSetupTape.draws_close b p.threshold) D).map _

theorem privacy (p : Shamir.Params (ZMod q) (Fin N)) (w b r : ℕ) (hw : 2*q≤2^w)
    (s t : Fin D → ZMod q) (next : Log (Fin D × Fin N) (ZMod q) → Fin D × Fin N) :
    CloseTo (run p w b r s next) (run p w b r t next) (2*(D*(p.threshold*((q:ℝ≥0∞)/2^b)))) := by
  have h := side p w b r hw s next
  rw [ThresholdGapMultiOpening.privacy p s t next r] at h
  simpa only [two_mul] using h.trans (side p w b r hw t next).symm

end Foundations.ThresholdGapMultiTape
