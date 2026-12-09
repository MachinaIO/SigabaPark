import Definitions.Def_Foundations_CommittedPrecisionBound
import Definitions.Def_Foundations_Impl_GenericThresholdSig_KeyLoop

/-! # Terminal simulator of the committed-circuit DDH test

Draw the first-stage instance and independent simulator response, both on
tape. A deterministic arithmetic call creates the shifted auxiliary values
and the linear commitment, after which the original terminal adversary runs.
The first-stage choice can retain its private state. -/
namespace Foundations.CommittedTerminal
open SigabaNeo Cslib Probability.PMF CommittedCircuit CommittedCircuitVector SigmaCircuit
open LinearSigma.Generic SigmaVectorContinuation Turing.MultiTapeTM
open GenericThresholdSig.KeyLoop (prepend run_prepend)
variable {q n m : ℕ} [Fact q.Prime] {G V C S : Type} [Fintype G] [AddCommGroup G]
  [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V] [DecidableEq G] [DecidableEq V]
variable (g : G) (ι : C ↪ ZMod q)
abbrev count (n m : ℕ) := n+1+m

def transcript (a : First q n m V C S) (v : G) (pairs : Fin m → G × G)
    (r : Fin (count n m) → ZMod q) : Transcript q n m G V :=
  let aux := shift (fun i => a.x (a.F.left i) • g) (pack v pairs)
  let F := formula a.F aux
  let z := (Fin.appendEquiv (n+1) m).symm r
  ((aux,equations g F z - ι a.challenge • target F),z)

theorem ideal (a : First q n m V C S) (v : G) (pairs : Fin m → G × G)
    (D : S → Transcript q n m G V → PMF Bool) :
    (uniformOfFintype (Fin (count n m) → ZMod q)).bind
      (fun r => D a.state (transcript g ι a v pairs r)) = ctx g ι D a (pack v pairs) := by
  unfold ctx SigmaAuxiliary.auxTest CommittedCircuitVector.inner
  simp only [Crypto.Protocols.SigmaProtocol.linearSimulate,PMF.bind_map,Function.comp_def]
  rw [← uniformOfFintype_map_equiv (Fin.appendEquiv (α:=ZMod q) (n+1) m).symm,PMF.bind_map]
  rfl

noncomputable def localCall (cap : ℕ) (M : Machine) := (prepend (frame []) cap).andThenLin (Carry.onFirst M (cap+1))

theorem local_run (cap : ℕ) (M : Machine) (w : Word) (h : w.length ≤ cap) :
    (localCall cap M).run w = (M.run []).map fun z => frame z++w := by
  rw [localCall,Machine.run_andThenLin,run_prepend _ _ _ h,PMF.pure_bind,Carry.run_onFirst]
  simp;omega

noncomputable def machine (cap t n m : ℕ) (first arithmetic D : Machine) :=
  (localCall cap first).andThenLin ((localCall cap (bits (t*count n m))).andThenLin (arithmetic.andThenLin D))

theorem run (cap t : ℕ) (first arithmetic test : Machine) (μ : PMF (First q n m V C S))
    (D : S → Transcript q n m G V → PMF Bool) (fst : First q n m V C S → Word)
    (arg : S → Transcript q n m G V → Word) (read : Word → Bool) (input : Word)
    (v : G) (pairs : Fin m → G × G) (h : input.length ≤ cap)
    (hμ : first.run [] = μ.map fst)
    (length : ∀ a∈μ.support,(frame (fst a)++input).length ≤ cap)
    (ha : ∀ a∈μ.support,∀ w : Word,w.length=t*count n m →
      arithmetic.run (frame w++(frame (fst a)++input)) =
        PMF.pure (arg a.state (transcript g ι a v pairs (LinearSigma.unpack q t (count n m) w))))
    (hd : ∀ s z,(test.run (arg s z)).map read = D s z) :
    ((machine cap t n m first arithmetic test).run input).map read =
      μ.bind fun a => (LinearSigma.draws q t (count n m)).bind
        fun r => D a.state (transcript g ι a v pairs r) := by
  rw [machine,Machine.run_andThenLin,local_run _ _ _ h,hμ,PMF.bind_map,PMF.bind_map,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro a h₁
  simp only [Function.comp_apply]
  rw [Machine.run_andThenLin,local_run _ _ _ (length a h₁),bits_run,PMF.bind_map,PMF.map_bind,
      ←LinearSigma.unpack_uniform,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro w hw
  simp only [Function.comp_apply,Machine.run_andThenLin,ha a h₁ w (BitString.length_of_mem_support_uniformList hw),
    PMF.pure_bind,hd]

theorem close (t : ℕ) (μ : PMF (First q n m V C S)) (D : S → Transcript q n m G V → PMF Bool)
    (v : G) (pairs : Fin m → G × G) :
    dist (μ.bind fun a => (LinearSigma.draws q t (count n m)).bind fun r => D a.state (transcript g ι a v pairs r))
      (μ.bind fun a => ctx g ι D a (pack v pairs)) ≤
      count n m * (((2^t%q:ℕ):ℝ)/(2:ℝ)^t) := by
  let k := fun r => μ.bind fun a => D a.state (transcript g ι a v pairs r)
  simp_rw [←ideal g ι _ _ _ D]
  rw [PMF.bind_comm μ,PMF.bind_comm μ]
  change dist ((LinearSigma.draws q t (count n m)).bind k) ((uniformOfFintype _).bind k) ≤ _
  rw [draws_iid,←iid_uniformOfFintype]
  exact (dist_bind_le ..).trans ((dist_iid_le ..).trans (mul_le_mul_of_nonneg_left
    (by simpa [LinearSigma.draw] using dist_map_natCast_uniformOfFintype_le (2^t) q) (Nat.cast_nonneg _)))

end Foundations.CommittedTerminal
