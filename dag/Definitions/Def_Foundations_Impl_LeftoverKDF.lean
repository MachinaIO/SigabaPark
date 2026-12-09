import Definitions.Def_Foundations_KDF
import Definitions.Def_Foundations_MachineKit
import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Event

/-!
# Public-seed hashing as a standard-model KDF

Boneh–Shoup, Theorem 8.11 (p. 334) and Definition 11.5 (p. 449).
A two-universal family on a finite source set is evaluated once, with a public
seed independent of the secret. The code takes the two-universal hash as its
component, with its deterministic tape program and clock. Its calling convention
is the KDF convention, so derivation adds zero machine steps or states.
The joint-distribution bound gives security whenever
`2^(secBits + zLen) ≤ 4 |Y|`, even for sparse sets of encoded secrets.
-/

namespace Foundations.LeftoverKDF
open SigabaNeo SigabaNeo.Tape Cslib Cslib.Probability
open scoped Cslib.Probability.PMF

instance (p : KDF.Params) : Nonempty p.xSet := Finset.nonempty_coe_sort.mpr p.xSet_nonempty
instance (p : KDF.Params) : Nonempty p.ySet := Finset.nonempty_coe_sort.mpr p.ySet_nonempty

abbrev Hash (p : KDF.Params) := p.xSet → p.ySet → (Fin p.zLen → Bool)

/-- Framed deterministic evaluator of the component hash, including its input-size certificate. -/
structure Evaluator (p : KDF.Params) (H : Hash p) where
  tapes : ℕ
  prog : XProg tapes
  input : Fin tapes
  output : Fin tapes
  maxInput : ℕ
  clock : ℕ
  wf : prog.WF
  cf : prog.CoinFree
  timeBound : prog.totalTimeT input output maxInput ≤ clock
  fits (x : p.xSet) (y : p.ySet) :
    (encodeTuple [KDF.paramsWord p, x.val, y.val]).length ≤ maxInput
  computes (x : p.xSet) (y : p.ySet) :
    Prog.run prog.flat (inputStore input (encodeTuple [KDF.paramsWord p, x.val, y.val])) output =
      encodeTuple [List.ofFn (H x y)]

variable {p : KDF.Params} {H : Hash p} (E : Evaluator p H)

noncomputable def impl : Impl KDF.sig where
  machine _ := Kit.machineC E.prog E.input E.output E.clock
  deterministic _ _ := Kit.deterministic_machineC _ E.cf _ _ _

def cost : ℕ := E.clock + 6 * (E.prog.size + 4) * 3 ^ E.tapes *
  Machine.entryBits E.tapes (E.prog.size + 4) 0

theorem cost_eq : KDF.cost (impl E) = (cost E) := by
  simpa [KDF.cost, impl, cost, Machine.cost] using
    Kit.cost_machineC E.prog E.input E.output E.clock

theorem eval_eq (x : p.xSet) (y : p.ySet) :
    KDF.eval p (impl E) x y = PMF.pure (List.ofFn (H x y)) := by
  simp only [KDF.eval, out1, Impl.run, impl,
    Kit.run_machineC _ E.wf _ _ E.timeBound _ (E.fits x y),
    Kit.law_eq_run_flat_of_coinFree _ E.cf, PMF.pure_map, E.computes]
  change PMF.pure ((decodeTuple 1 (encodeTuple [List.ofFn (H x y)])).getD 0 []) = _
  rw [show 1 = [List.ofFn (H x y)].length by rfl, decodeTuple_encodeTuple]
  rfl

theorem wellDefined : KDF.WellDefined p (impl E) := by
  intro x hx y hy
  rw [eval_eq E ⟨x,hx⟩ ⟨y,hy⟩]
  simp [prob, PMF.toOuterMeasure_pure_apply]

private def pack (p : KDF.Params) (v : p.xSet × (Fin p.zLen → Bool)) :=
  encodeTuple [KDF.paramsWord p, v.1.val, List.ofFn v.2]

private noncomputable def realLaw (H : Hash p) :=
  seededHash (Probability.PMF.uniformOfFintype p.xSet) (Probability.PMF.uniformOfFintype p.ySet) H

private noncomputable def idealLaw (p : KDF.Params) :=
  (Probability.PMF.uniformOfFintype p.xSet).bind fun x =>
    (Probability.PMF.uniformOfFintype ((Fin p.zLen → Bool))).map (x, ·)

private theorem challenge_eq (b : Bool) : KDF.challenge p (impl E) b =
    (if b then idealLaw p else realLaw H).map (pack p) := by
  cases b <;> simp [KDF.challenge, KDF.uniformX, KDF.uniformY,
    ← Probability.PMF.uniformOfFintype_finset_map_val, idealLaw, realLaw,
    seededHash, pack, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
    eval_eq E, uniformWord, BitString.uniformList, PMF.bind_const]
  rfl

/-- The bound is independent of the running time and description of the distinguisher. -/
theorem advantage (hu : IsTwoUniversal (Probability.PMF.uniformOfFintype p.xSet) H)
    (A : Machine) :
    4 * (KDF.kdfProb p (impl E) false A - KDF.kdfProb p (impl E) true A)^2 *
      p.ySet.card ≤ (2 : ℝ)^p.zLen := by
  let test := fun v => (A.run (pack p v)).map fun w => decide (w = [true])
  have he (b : Bool) : KDF.kdfProb p (impl E) b A =
      (((if b then idealLaw p else realLaw H).bind test) true).toReal := by
    rw [KDF.kdfProb, challenge_eq, PMF.bind_map]
    change _ = (((if b then idealLaw p else realLaw H).bind fun v =>
      (A.run (pack p v)).map fun w => decide (w = [true])) true).toReal
    rw [← PMF.map_bind, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 2
    ext w
    simp
  rw [he false, he true]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  have hd := Probability.PMF.abs_bind_apply_toReal_sub_le_dist (realLaw H) (idealLaw p) test true
  have hs := hu.leftover_hash_sq (Probability.PMF.uniformOfFintype p.ySet)
  change 4 * dist (realLaw H) (idealLaw p) ^ 2 ≤ _ at hs
  simp [Probability.PMF.collisionProbability_uniform] at hs
  have hcard : (0 : ℝ) < p.ySet.card := by exact_mod_cast p.ySet_nonempty.card_pos
  have hsq := mul_self_le_mul_self (abs_nonneg _) hd
  rw [← sq, sq_abs, ← sq] at hsq
  apply (le_div_iff₀ hcard).mp
  calc
    _ ≤ 4 * dist (realLaw H) (idealLaw p)^2 := by linarith
    _ ≤ _ := by simpa [div_eq_mul_inv] using hs

theorem secure (hu : IsTwoUniversal (Probability.PMF.uniformOfFintype p.xSet) H)
    (hb : 2 ^ (p.secBits + p.zLen) ≤ 4 * p.ySet.card) : KDF.SecureKDF p (impl E) := by
  intro A
  have hh := advantage E hu A
  have hb' : (2 : ℝ)^p.secBits * 2^p.zLen ≤ 4 * p.ySet.card := by
    exact_mod_cast (pow_add 2 p.secBits p.zLen ▸ hb)
  have hc : (1 : ℝ) ≤ A.cost := by exact_mod_cast A.one_le_cost
  unfold IndistBits
  apply le_trans _ hc
  apply (le_of_mul_le_mul_right (a := (2:ℝ)^p.zLen) · (by positivity))
  nlinarith [mul_le_mul_of_nonneg_right hb'
    (sq_nonneg (KDF.kdfProb p (impl E) false A - KDF.kdfProb p (impl E) true A))]

end Foundations.LeftoverKDF
