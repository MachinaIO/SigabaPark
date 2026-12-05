import Definitions.Def_Foundations_CyclicParity
import Definitions.Def_Foundations_Compose
/-! # Product parity on modular-unit inputs
Each input frame carries a modulus, unit residue, coefficient one and public
half-order. The two half-order tests run on their respective frames. A three-bit
frame rotation preserves the first decision, and the final tape program emits
the disjunction. The bound includes framing, both clocks and the transition tables.
-/
namespace Foundations.CyclicParityPair
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing MultiTapeTM GlueP GGMHM ElGamalM
def rotateP : Prog 42 := mvL 1 0 3 ⨾ .prim (.copy 41 0) ⨾ mvL 41 1 3
def mergeP : Prog 42 := .prim (.tail 0) ⨾ .ifBit 0 (putW 41 [true])
  (dropL 0 3 ⨾ .ifBit 0 (putW 41 [true]) (putW 41 [false]))
def cap (L E : ℕ) := 24*L+8*E+20
noncomputable def liftM (L E : ℕ) := Carry.onFirst (CyclicParity.testM L E) (cap L E)
noncomputable def both (L E : ℕ) := (liftM L E).andThenLin
  ((boundedM rotateP (cap L E)).andThenLin ((liftM L E).andThenLin (boundedM mergeP 6)))

theorem rotshape : rotateP.LoopFree ∧ rotateP.CoinFree := ⟨⟨lf_mvL ..,trivial,lf_mvL ..⟩,rfl⟩
theorem mershape : mergeP.LoopFree ∧ mergeP.CoinFree := ⟨⟨trivial,loopFree_putW ..,lf_dropL ..,loopFree_putW ..,loopFree_putW ..⟩,rfl⟩

theorem rotate_run (N : ℕ) (b : Bool) (y : List Bool) (hy : (frame y).length+3≤N) :
    (boundedM rotateP N).run (frame [b] ++ frame y) = PMF.pure (frame y ++ frame [b]) := by
  rw [run_boundedM _ rotshape.1 rotshape.2,List.take_of_length_le (by simp at hy ⊢; omega)]
  simp [rotateP,run_seq,run_mvL (show (1:Fin 42) ≠ 0 by decide),run_mvL (show (41:Fin 42) ≠ 1 by decide),
    inputStore,run_prim,Prim.apply,frame]

theorem merge_run (a b : Bool) :
    (boundedM mergeP 6).run (frame [a] ++ frame [b]) = PMF.pure [a || b] := by
  rw [run_boundedM _ mershape.1 mershape.2]
  cases a <;> cases b <;> rfl

def packet (L E n h : ℕ) (u v : (ZMod n)ˣ) :=
  frame (AccumulatorPower.input L E n 1 (u : ZMod n).val h) ++
    frame (AccumulatorPower.input L E n 1 (v : ZMod n).val h)

theorem law (L E n h : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^L) (he : h<2^E)
    (g : (ZMod n)ˣ) (a b : ℕ) (pos : 0<h) (ord : orderOf g=2*h) :
    (both L E).run (packet L E n h (g^a) (g^b)) = PMF.pure [decide (Even ((a*b)%(2*h)))] := by
  let x := AccumulatorPower.input L E n 1 ((g^a : (ZMod n)ˣ) : ZMod n).val h
  let y := AccumulatorPower.input L E n 1 ((g^b : (ZMod n)ˣ) : ZMod n).val h
  have lx : (frame x).length = 12*L+4*E+9 := by simp [x,AccumulatorPower.input,encodeTuple_cons,encodeTuple_nil];omega
  have ly : (frame y).length = 12*L+4*E+9 := by simp [y,AccumulatorPower.input,encodeTuple_cons,encodeTuple_nil];omega
  have xy : (frame x ++ frame y).length ≤ cap L E := by simp only [List.length_append,lx,ly,cap];omega
  have yy : (frame y).length+3 ≤ cap L E := by rw [ly]; unfold cap;omega
  change (both L E).run (frame x ++ frame y) = _
  rw [both,liftM,Machine.run_andThenLin,Carry.run_onFirst _ _ _ _ xy,
    CyclicParity.test_law L E n h hn hw he,PMF.pure_map,PMF.pure_bind,
    Machine.run_andThenLin,rotate_run _ _ _ yy,PMF.pure_bind,Machine.run_andThenLin,
    Carry.run_onFirst _ _ _ _ (by simpa using yy), CyclicParity.test_law L E n h hn hw he,
    PMF.pure_map,PMF.pure_bind,merge_run]
  congr 2
  have eq := CyclicParity.product_iff g a b h pos ord
  by_cases ha : (g^a)^h=1 <;> by_cases hb : (g^b)^h=1 <;> simp_all

def wireConst := GGMHM.KM+6*3^42*65*241
def wireBound (L E : ℕ) := wireConst*(cap L E+rotateP.pcount+2)^2
def mergeBound := wireConst*(6+mergeP.pcount+2)^2
def liftBound (L E : ℕ) := Carry.onFirstFactor (cap L E)*(CyclicParity.factor*(L+E+1)^4*(4*L+6)^2)
def bound (L E : ℕ) := 500000*liftBound L E*
  (500000*wireBound L E*(500000*liftBound L E*mergeBound))

theorem cost (L E : ℕ) : (both L E).cost ≤ bound L E := by
  have l : (liftM L E).cost ≤ liftBound L E := (Carry.cost_onFirst_le ..).trans
    (Nat.mul_le_mul_left _ (CyclicParity.test_cost ..))
  have r := cost_boundedM_le _ rotshape.1 (cap L E)
  have m := cost_boundedM_le _ mershape.1 6
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ l)
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ r)
  exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ l) m)
end Foundations.CyclicParityPair
