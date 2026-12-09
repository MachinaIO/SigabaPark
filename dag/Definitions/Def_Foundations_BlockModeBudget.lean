import Definitions.Def_Foundations_CMACStandardMachine
import Definitions.Def_Foundations_ANSIRawMachine

/-! # Concrete time and description budgets for the standard-mode evaluators
All tape stages are loop-free; pcount includes every branch of the generated
straight-line program. Every underlying block-machine call includes its clock
and description. -/
namespace Foundations.BlockModeBudget
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP ElGamalM GGMHM BlockTagStages CMACDoubling
open HashAuthMachine (decoded decodeP)

def bounded (P : Prog 42) (B : ℕ) := (KM+6*3^42*65*241)*(B+pcount P+2)^2
def parsing (ins : List (Fin 42)) (P : Prog 42) (B N : ℕ) := KM*(N+ins.length*(8*B+2)+pcount P+2)^2
def seqCost (x y : ℕ) := 500000*x*y
def decodedCost (t m : ℕ) := seqCost m (bounded (decodeP t) t)
def trunc (n w : ℕ) := parsing [1] (cutP w) (n+1) (2*n+1)

theorem dc (M : Machine) : (decoded M).cost ≤ decodedCost M.time M.cost :=
  (Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul_left _ (cost_boundedM_le _ (lf_dec1P ..) _))

theorem sc {A B : Machine} {a b : ℕ} (ha : A.cost ≤ a) (hb : B.cost ≤ b) :
    (A.andThenLin B).cost ≤ seqCost a b :=
  (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb)

theorem tc (n w : ℕ) : (cut n w).cost ≤ trunc n w := cost_parseM_le _ (cut_flags ..).1 ..

def cmac (p : Cipher.Params) (c : BlockCipher.Params) (r k : W) (T w t m : ℕ) :=
  let n := c.blockLen
  let a := CMACStandardMachine.job c k
  let B := CMACStandardMachine.cap p c k T
  let post := CMACKeyedInput.post r (Cipher.paramsWord p) k n T B
  let prep := 250000000000 * bounded (carryP a T) T * parsing [7,4] post (B+1) (4*B+4) *
      (4*(2*(a.length+T)+2)+15921400) * decodedCost t m
  seqCost prep (seqCost (CBCChain.factor p c (T+n)*m^6) (trunc n w))

theorem cmac_cost (p : Cipher.Params) (c : BlockCipher.Params) (r k : W) (G : Machine) (T w : ℕ) :
    (CMACStandardMachine.machine p c r k G T w).cost ≤ cmac p c r k T w G.time G.cost := by
  apply sc _ (sc (CBCTagMachine.cost ..) (tc ..))
  apply (Carry.cost_carry_le ..).trans
  unfold Carry.carryFactor Carry.onFirstFactor
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (cost_boundedM_le _ (carry_flags ..).1 _))
    (cost_parseM_le _ (CMACKeyedInput.flags ..).1 ..))) (dc G)

def ansi (p : Cipher.Params) (c : BlockCipher.Params) (k j : W) (L w tC m e : ℕ) :=
  let n := c.blockLen
  let P := (KM + 6 * 3^42 * 65 * 241) * (n*L + (n*L+1)*(n+5) + 3)^2
  let I := fun a key B => bounded (ANSIRawMachine.inputP a key B) B
  seqCost P (seqCost (I (Cipher.paramsWord p) k (n*(L+1)))
    (seqCost (decodedCost tC (CBCChain.factor p c (L+1)*m^6))
      (seqCost (I (CBCI.pwB c) j n) (seqCost e (trunc n w)))))

theorem ansi_cost (p : Cipher.Params) (c : BlockCipher.Params) (k j : W) (G E : Machine) (L w : ℕ) :
    let C := CBCTagMachine.machine p c (L+1) G
    (ANSIRawMachine.machine p c k j G E L w).cost ≤ ansi p c k j L w C.time G.cost E.cost := by
  let C := CBCTagMachine.machine p c (L+1) G
  have d : (decoded C).cost ≤ decodedCost C.time (CBCChain.factor p c (L+1)*G.cost^6) := by
    apply (dc C).trans;exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (CBCTagMachine.cost ..))
  exact sc (EncodedPRFPadTape.padding_cost ..) (sc (cost_boundedM_le _ (ANSIRawMachine.flags ..).1 _)
    (sc d (sc (cost_boundedM_le _ (ANSIRawMachine.flags ..).1 _) (sc (le_refl _) (tc ..)))))

end Foundations.BlockModeBudget
