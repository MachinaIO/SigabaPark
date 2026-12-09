import Definitions.Def_Foundations_RSABlinderTrial

/-! # Repeated native blinder trials in the interactive RSA experiment
Each iteration invokes the compiled modular-arithmetic sampler. Its empty
output denotes rejection. The retained residue has the bounded rejection
law, including the exact mass of timeout. -/
namespace Foundations.RSARevealTrialLaw
open SigabaNeo SigabaNeo.Lattices.Algo Cslib RSATDF RSARevealRange RSARevealFairTape
variable {n : ℕ} [NeZero n]

noncomputable def trials (machine : Machine) (x : List Bool) : ℕ → PMF (Option ℕ)
  | 0 => PMF.pure none
  | T+1 => (machine.run x).bind fun r => if r=[] then trials machine x T else PMF.pure (some (val r))

theorem law (w e b T : ℕ) (hn : 1<n) (hw : n<2^w) (hb : b<n) (u : (ZMod n)ˣ) :
    trials (RSABlinderTrial.machine w e b) (RSABlinderTrial.input w n (u:ZMod n).val) T =
      draw w e b T hb u := by
  rw [RSARevealFairTape.law]
  have width : 0<w := by by_contra! h;have : w=0 := by omega
                         simp [this] at hw;omega
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [trials,RSABlinderTrial.law _ _ _ _ _ hn hw (u:ZMod n).val_lt hb,
      PMF.bind_map,tryLoop_succ,tryStep,←MachineLemmas.uniformBelow_two_pow,PMF.bind_map]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro r hr
    have rl:=BitString.length_of_mem_support_uniformList hr
    have ne : r≠[] := by intro eq;subst r;simp at rl;omega
    have img : (image e u (val r : ZMod n)).val=(u:ZMod n).val*(val r)^e%n := by
      rw [image,mul_comm,←ZMod.natCast_zmod_val (u:ZMod n),←Nat.cast_pow,←Nat.cast_mul,ZMod.val_natCast,ZMod.natCast_zmod_val]
    have he := legal e b hb u (val r)
    rw [img] at he
    by_cases a : val r ∈ accepted e b hb u
    · simp [RSABlinderTrial.result,he.mp a,a,ne]
    · simp [RSABlinderTrial.result,mt he.mpr a,a,ih,MachineLemmas.uniformBelow_two_pow]

theorem timeout (l e T : ℕ) (hl : 0<l) (hn : 1<n) (hw : n<2^(2*l)) (hb : bound l<n)
    (hbound : n≤4*bound l) (u : (ZMod n)ˣ) (perm : Function.Bijective (image e u)) :
    (trials (RSABlinderTrial.machine (2*l) e (bound l))
      (RSABlinderTrial.input (2*l) n (u:ZMod n).val) T none).toReal=(3/4:ℝ)^T := by
  rw [law _ _ _ _ hn hw hb u,rsaClock _ _ _ hl hb hbound u perm]
end Foundations.RSARevealTrialLaw
