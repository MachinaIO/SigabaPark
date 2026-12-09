import Definitions.Def_Foundations_AccumulatorSignedPower
import Definitions.Def_Foundations_GlueP_Bounded
import Definitions.Def_Foundations_Impl_HashSign

/-!
# Lossless reduction from contradictory prime-accumulator openings to strong RSA

Boneh–Shoup §10.9, pp. 421–422. Both machines receive the same public input.
The adversary selects the commitment: its membership witness and prime determine
the only commitment that verifies. The other witness and signed coefficient
must verify against this commitment and the public base. Allowing any prime
label covers every label returned by a prime-valued hash.

The adversary's output is a frame containing the binary input of the signed
extractor, followed by the claimed prime in P bits. The root finder returns the
standard pair of framed integers (root, exponent). All redundant copies of a
word in a valid opening are fixed by its encoding. The reduction preserves the
exponent instead of evaluating a hash in the reduction.
-/

namespace Foundations.AccumulatorBinding

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open Foundations.SchnorrM.SchnorrImpl

def opening {n : ℕ} (L E P : ℕ) (a b : (ZMod n)ˣ) (γ : ℤ) (p : ℕ) :=
  encodeTuple [AccumulatorSignedPower.input L E n (b : ZMod n).val (a : ZMod n).val
    γ.natAbs (decide (γ < 0)), toBits P p]

def doubleOpen {n : ℕ} (L E P : ℕ) (g : (ZMod n)ˣ) (out : List Bool) : Prop :=
  ∃ (a b c : (ZMod n)ˣ) (γ : ℤ) (p : ℕ), γ.natAbs < 2^E ∧ p < 2^P ∧ p.Prime ∧
    out = opening L E P a b γ p ∧ a^p = c ∧ b^p*c^γ = g

def root {n : ℕ} (L P : ℕ) (g : (ZMod n)ˣ) (out : List Bool) : Prop :=
  ∃ x < n, ∃ p < 2^P, 1 < p ∧ out = encodeTuple [toBits L x,toBits P p] ∧
    (x : ZMod n)^p = (g : ZMod n)

noncomputable def unbox (L : ℕ) := GlueP.boundedM (rd 41 L []) (2*L+1)

theorem unbox_run (L x : ℕ) :
    (unbox L).run (encodeTuple [toBits L x]) = PMF.pure (toBits L x) := by
  rw [unbox,GlueP.run_boundedM _ (lf_rd ..) (cf_rd ..),List.take_of_length_le
    (by simp [encodeTuple_cons, encodeTuple_nil])]
  rw [AccumulatorPower.readArg (by decide : (41 : Fin 42) ≠ 0) _ (toBits L x) [] []
    (by simp [inputStore]) (by simp [inputStore]) _ (length_toBits ..)]
  simp

def unboxBound (L : ℕ) := (GGMHM.KM + 6*3^42*65*241)*(5*L+5)^2

theorem unbox_cost (L : ℕ) : (unbox L).cost ≤ unboxBound L := by
  apply (GlueP.cost_boundedM_le _ (lf_rd ..) _).trans
  unfold unboxBound
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [pcount_rd]; omega

def cap (L E P : ℕ) := 2*AccumulatorSignedPower.fullCap L E + 2*P+2

noncomputable def step (L E P : ℕ) := Carry.onFirst
  ((AccumulatorSignedPower.machine L E).andThenLin (unbox L)) (cap L E P)

noncomputable def reduce (L E P : ℕ) (A : Machine) := A.andThenLin (step L E P)

def factor (L E P : ℕ) := 500000 * (Carry.onFirstFactor (cap L E P) *
  (500000 * AccumulatorSignedPower.bound L E * unboxBound L))

theorem reduce_cost (L E P : ℕ) (A : Machine) :
    (reduce L E P A).cost ≤ factor L E P * A.cost := by
  have h := (Machine.cost_andThenLin_le_mul (AccumulatorSignedPower.machine L E) (unbox L)).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (AccumulatorSignedPower.cost L E)) (unbox_cost L))
  have hs := (Carry.cost_onFirst_le ((AccumulatorSignedPower.machine L E).andThenLin (unbox L))
    (cap L E P)).trans (Nat.mul_le_mul_left _ h)
  exact (Machine.cost_andThenLin_le_mul A (step L E P)).trans
    ((Nat.mul_le_mul_left (500000 * A.cost) hs).trans_eq (by unfold factor; ring))

theorem success (L E P n : ℕ) [NeZero n] (hn : 1 < n) (hw : n < 2^L) (g : (ZMod n)ˣ)
    (A : Machine) (challenge : List Bool) :
    prob (A.run challenge) (doubleOpen L E P g) ≤ prob ((reduce L E P A).run challenge) (root L P g) := by
  rw [reduce,Machine.run_andThenLin]
  apply HashSign.prob_le_bind
  intro out _ hopen z hz
  obtain ⟨a,b,c,γ,p,hγ,hp,hprime,rfl,hm,hv⟩ := hopen
  obtain ⟨x,hx,hr,he,hg⟩ := (AccumulatorSignedPower.extraction_spec L E).2 n hn hw
    a b c g p γ hγ hprime hm hv
  let u := AccumulatorSignedPower.input L E n (b : ZMod n).val (a : ZMod n).val γ.natAbs (decide (γ < 0))
  have hu : u.length = AccumulatorSignedPower.fullCap L E := by
    simp [u,AccumulatorSignedPower.input,AccumulatorSignedPower.rest,AccumulatorSignedPower.fullCap,
      encodeTuple_cons,encodeTuple_nil]; omega
  have hcap : (MultiTapeTM.frame u ++ encodeTuple [toBits P p]).length ≤ cap L E P := by
    simp [hu,cap,encodeTuple_cons,encodeTuple_nil]; omega
  have hopen : opening L E P a b γ p = MultiTapeTM.frame u ++ encodeTuple [toBits P p] :=
    frame_append u [toBits P p]
  have hstep : (step L E P).run (opening L E P a b γ p) =
      PMF.pure (MultiTapeTM.frame (toBits L x) ++ encodeTuple [toBits P p]) := by
    rw [hopen,step,Carry.run_onFirst _ _ _ _ hcap,Machine.run_andThenLin]
    have hroot : (AccumulatorSignedPower.machine L E).run u = PMF.pure (encodeTuple [toBits L x]) := hr
    rw [hroot,PMF.pure_bind,unbox_run,PMF.pure_map]
  rw [hstep,PMF.support_pure,Set.mem_singleton_iff] at hz
  exact ⟨x,hx,p,hp,he,hz.trans (frame_append _ _).symm,hg⟩

/-- Distribution over all admissible moduli and public unit-group bases of
the indicated bit width. No distributional assumption is needed for the reduction. -/
abbrev Instance (L : ℕ) :=
  (n : {n : ℕ // 1 < n ∧ n < 2^L}) × (ZMod n.val)ˣ

def publicWord {L : ℕ} (z : Instance L) :=
  encodeTuple [toBits L z.1.val,toBits L (z.2 : ZMod z.1.val).val]

noncomputable def advantage {L : ℕ} (law : PMF (Instance L)) (A : Machine)
    (accept : (z : Instance L) → List Bool → Prop) : ℝ :=
  prob (law.bind fun z => (A.run (publicWord z)).map fun out => (z,out))
    (fun t => accept t.1 t.2)

theorem average (L E P : ℕ) (law : PMF (Instance L)) (A : Machine) :
    advantage law A (fun z => doubleOpen L E P z.2) ≤
      advantage law (reduce L E P A) (fun z => root L P z.2) := by
  unfold advantage prob
  apply ENNReal.toReal_mono (HashSign.outer_ne_top _ _)
  rw [PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_bind_apply]
  apply tsum_le_tsum
  intro z
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
  let _ : NeZero z.1.val := ⟨by have := z.1.property.1; omega⟩
  exact (ENNReal.toReal_le_toReal (HashSign.outer_ne_top _ _) (HashSign.outer_ne_top _ _)).mp
    (success L E P z.1.val z.1.property.1 z.1.property.2 z.2 A (publicWord z))

theorem bits (L E P s k : ℕ) (law : PMF (Instance L))
    (hstrong : ∀ B : Machine, WinBits k B.cost (advantage law B (fun z => root L P z.2)))
    (hparam : (2 : ℝ)^s * factor L E P ≤ 2^k) (A : Machine) :
    WinBits s A.cost (advantage law A (fun z => doubleOpen L E P z.2)) :=
  NumberKit.winBits_of_reduction (c := 1) (δ := 0) (by norm_num) (by norm_num)
    A.one_le_cost (by simpa using average L E P law A) (reduce_cost L E P A)
    (hstrong (reduce L E P A)) (by simpa using hparam)

end Foundations.AccumulatorBinding
