import Definitions.Def_Foundations_AccumulatorPower
import Definitions.Def_Foundations_GlueP_Bounded
import Mathlib.GroupTheory.OrderOfElement

/-! # Half-order powering in cyclic groups
Boneh–Shoup, Lemmas 16.1–16.2. The generic evaluation counts group products.
For modular units the four-frame exponentiation and one-frame comparison have
a uniform polynomial bit-machine cost including description length. -/
namespace Foundations.CyclicParity
open SigabaNeo.Lattices.Algo
variable {G : Type*} [Group G]

/-- Binary powering, instrumented in group multiplications. The public exponent
is supplied in the little-endian encoding used by the modular arithmetic kit. -/
def evaluate (u : G) : List Bool → G × ℕ
  | [] => (1,0)
  | bit :: bits =>
    let (z,c) := evaluate (u*u) bits
    if bit then (u*z,c+2) else (z,c+1)

theorem evaluate_spec (u : G) (bits : List Bool) :
    (evaluate u bits).1 = u^(val bits) ∧ (evaluate u bits).2 ≤ 2*bits.length := by
  induction bits generalizing u with
  | nil => simp [evaluate,val]
  | cons b bs ih =>
    obtain ⟨v,c⟩ := ih (u*u)
    cases b <;> constructor <;> simp only [evaluate,Bool.false_eq_true,ite_false,ite_true,Prod.fst,Prod.snd,val,List.length_cons] <;> first | omega | (simp [← pow_two,← pow_mul,pow_add]; simpa only [← pow_two,← pow_mul] using v)

theorem parity_iff (g : G) (a h : ℕ) (pos : 0<h) (ord : orderOf g=2*h) :
    (g^a)^h=1 ↔ Even a := by
  rw [← pow_mul,← orderOf_dvd_iff_pow_eq_one,ord,even_iff_two_dvd]
  exact ⟨Nat.dvd_of_mul_dvd_mul_right pos,fun d => Nat.mul_dvd_mul_right d h⟩

theorem product_iff (g : G) (a b h : ℕ) (pos : 0<h) (ord : orderOf g=2*h) :
    ((g^a)^h=1 ∨ (g^b)^h=1) ↔ Even ((a*b)%(2*h)) := by
  rw [parity_iff g a h pos ord,parity_iff g b h pos ord,← Nat.even_mul,
    even_iff_two_dvd,even_iff_two_dvd,Nat.dvd_mod_iff (dvd_mul_right 2 h)]


open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo GlueP GGMHM ElGamalM
def oneFrame (L : ℕ) := encodeTuple [toBits L 1]
def compareP (L : ℕ) : Prog 42 := putW 1 (oneFrame L) ⨾ .prim (.eq 0 1 41)
noncomputable def testM (L E : ℕ) : Machine :=
  (AccumulatorPower.machine L E).andThenLin (boundedM (compareP L) (2*L+1))
theorem shape (L : ℕ) : (compareP L).LoopFree ∧ (compareP L).CoinFree := by
  refine ⟨⟨loopFree_putW ..,trivial⟩,?_⟩
  have h := coinFree_putW (1:Fin 42) (oneFrame L)
  simpa [compareP,Prog.CoinFree,Prog.coinFreeB] using h

def factor := 500000*RSATDF.FSI.costF*(GGMHM.KM+6*3^42*65*241)
theorem test_cost (L E : ℕ) :
    (testM L E).cost ≤ factor*(L+E+1)^4*(4*L+6)^2 := by
  have a := AccumulatorPower.cost L E
  have b := cost_boundedM_le _ (shape L).1 (2*L+1)
  have eq : pcount (compareP L) = 2*L+3 := by simp [compareP,pcount,pcount_putW,oneFrame,encodeTuple_cons,encodeTuple_nil]
  rw [eq] at b
  apply (Machine.cost_andThenLin_le_mul ..).trans
  change _ ≤ _
  have hb : 2*L+1+(2*L+3)+2 ≤ 4*L+6 := by omega
  have co := Nat.mul_le_mul (Nat.mul_le_mul_left 500000 a) (b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)))
  exact co.trans_eq (by unfold factor; ring)

theorem test_law (L E n h : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^L) (he : h<2^E)
    (u : (ZMod n)ˣ) : (testM L E).run (AccumulatorPower.input L E n 1 (u : ZMod n).val h) =
      PMF.pure [decide (u^h=1)] := by
  have run := AccumulatorPower.run_machine L E n 1 (u : ZMod n).val h hw hn (ZMod.val_lt _) he
  rw [testM,Machine.run_andThenLin,run,PMF.pure_bind,run_boundedM _ (shape L).1 (shape L).2,
    List.take_of_length_le (by simp [encodeTuple_cons,encodeTuple_nil])]
  let z := ((u : ZMod n)^h).val
  have rz : (u : ZMod n).val ^ h % n = z := by
    rw [← ZMod.val_natCast]; simp [z]
  have hv : z<n := ZMod.val_lt _
  have eq : encodeTuple [toBits L z]=oneFrame L ↔ u^h=1 := by
    constructor
    · intro e
      have w : toBits L z=toBits L 1 := by simpa [oneFrame] using encodeTuple_injective e
      have zz := congrArg val w
      rw [ModArith.toBits_lt_val (hv.trans hw),ModArith.toBits_lt_val (hn.trans hw)] at zz
      apply Units.ext
      apply (ZMod.val_injective n)
      simpa [z,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn] using zz
    · intro hu
      have hu' := congrArg (fun v : (ZMod n)ˣ => (v : ZMod n).val) hu
      have zz : z=1 := by simpa [z,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn] using hu'
      simp [oneFrame,zz]
  simp [compareP,run_seq,run_putW,run_prim,Prim.apply,inputStore,rz,eq]
end Foundations.CyclicParity
