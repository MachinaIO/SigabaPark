import Definitions.Def_Foundations_CBC_ChainImplP

/-! # Uniform cost of the table-free CBC implementation -/
namespace Foundations.CBCChain
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GGMHM GlueP ElGamalM CBCI MerkleBounds

def glueBound (q : BlockCipher.Params) (B : ℕ) := KM*(200*(B+(pwB q).length+q.blockLen+1))^2

theorem core_count (e : Bool) (q : BlockCipher.Params) (B : ℕ) :
    (initP e q B).pcount ≤ 100*(B+(pwB q).length+q.blockLen+1) ∧
    (stepP e q B).pcount ≤ 100*(B+(pwB q).length+q.blockLen+1) := by
  cases e <;> simp [initP,stepP,active,pack,pcount,Prog.nop,pcount_frmL,pcount_putW,pcount_rdN,pcount_mvL] <;> omega

theorem glue_cost (e : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) :
    let B := cap p q L
    (inM e p q L).cost≤glueBound q B ∧ (stepM e p q L).cost≤glueBound q B ∧ (finM p q L).cost≤glueBound q B := by
  let B := cap p q L
  have hs := core_count e q B
  refine ⟨?_,?_,?_⟩
  · cases e
    · apply (cost_parseM_le [1,2,3] (init_shape false q B).1 B B).trans
      apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
      change B+3*(8*B+2)+(initP false q B).pcount+2 ≤ 200*(B+(pwB q).length+q.blockLen+1);omega
    · apply (cost_parseCM_le [1,2,3] q.blockLen (init_shape true q B).1 B B).trans
      apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
      change B+3*(8*B+2)+3*q.blockLen+(initP true q B).pcount+3 ≤ 200*(B+(pwB q).length+q.blockLen+1);omega
  · apply (cost_parseM_le fields (step_shape e q B).1 B B).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    change B+5*(8*B+2)+(stepP e q B).pcount+2 ≤ 200*(B+(pwB q).length+q.blockLen+1);omega
  · apply (cost_parseM_le fields (lf_frmL 41 B [5]) B B).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    change B+5*(8*B+2)+(frmL 41 B [5]).pcount+2 ≤ 200*(B+(pwB q).length+q.blockLen+1)
    rw [pcount_frmL];simp;omega

structure Params where
  p : Cipher.Params
  q : BlockCipher.Params
  count : ℕ

def publicSize (i : Params) := (Cipher.paramsWord i.p).length+(pwB i.q).length+i.q.keyLen+i.q.blockLen+i.count

def factor (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) :=
  let B := cap p q L
  let A := glueBound q B
  500000*A*(KL*(B+L+A+A+1)^8)

theorem mode_cost (e : Bool) (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (G : Machine) :
    (mode e p q L G).cost ≤ factor p q L*G.cost^6 := by
  let B := cap p q L
  let A := glueBound q B
  let I := inM e p q L
  let R := stepM e p q L
  let F := finM p q L
  let r := rounds q L
  obtain ⟨hi,hs,hf⟩ := glue_cost e p q L
  have hr : r≤L := by unfold r rounds;split <;> omega
  have hc : MLoop.loopC R F B r ≤ KL*(B+L+A+A+1)^8 := by
    apply (loopC_le R F B r).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    change _ ≤ B+L+A+A+1
    change R.cost ≤ A at hs
    change F.cost ≤ A at hf
    omega
  calc (mode e p q L G).cost ≤ 500000*I.cost*(MLoop.loopMachine G R F B r).cost := Machine.cost_andThenLin_le_mul ..
    _ ≤ 500000*A*(MLoop.loopC R F B r*G.cost^6) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) (MLoop.cost_loopMachine_le_pow ..)
    _ ≤ 500000*A*((KL*(B+L+A+A+1)^8)*G.cost^6) := by gcongr
    _ = _ := by unfold factor;dsimp [A,B];ring

theorem impl_cost : ∃ K D : ℕ, ∀ i : Params, ∀ bc : Impl BlockCipher.sig,
    Cipher.cost (impl i.p i.q i.count bc) ≤ K*(publicSize i+1)^D*(BlockCipher.cost bc)^6 := by
  have cp : Poly publicSize (fun i => (Cipher.paramsWord i.p).length) := linear fun i => by unfold publicSize;omega
  have bp : Poly publicSize (fun i => (pwB i.q).length) := linear fun i => by unfold publicSize;omega
  have key : Poly publicSize (fun i => i.q.keyLen) := linear fun i => by unfold publicSize;omega
  have n : Poly publicSize (fun i => i.q.blockLen) := linear fun i => by unfold publicSize;omega
  have L : Poly publicSize Params.count := linear fun i => by unfold publicSize;omega
  have bound : Poly publicSize (fun i => cap i.p i.q i.count) := by
    unfold cap room
    repeat' first | with_reducible apply const | with_reducible exact cp | with_reducible exact bp | with_reducible exact key | with_reducible exact n | with_reducible exact L | with_reducible apply Poly.mul | with_reducible apply Poly.add
  have ag : Poly publicSize (fun i => glueBound i.q (cap i.p i.q i.count)) :=
    (const KM).mul (((const 200).mul (((bound.add bp).add n).add (const 1))).pow 2)
  have fac : Poly publicSize (fun i => factor i.p i.q i.count) :=
    ((const 500000).mul ag).mul ((const KL).mul (((((bound.add L).add ag).add ag).add (const 1)).pow 8))
  obtain ⟨K,D,h⟩ := fac.add fac
  refine ⟨K,D,fun i bc => ?_⟩
  have enc := mode_cost true i.p i.q i.count (bc.machine BlockCipher.Alg.enc)
  have dec := mode_cost false i.p i.q i.count (bc.machine BlockCipher.Alg.dec)
  have he : (bc.machine BlockCipher.Alg.enc).cost ≤ BlockCipher.cost bc := by unfold BlockCipher.cost Machine.cost;omega
  have hd : (bc.machine BlockCipher.Alg.dec).cost ≤ BlockCipher.cost bc := by unfold BlockCipher.cost Machine.cost;omega
  have he' := enc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 6))
  have hd' := dec.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 6))
  have h' : Cipher.cost (impl i.p i.q i.count bc) = (mode true i.p i.q i.count (bc.machine BlockCipher.Alg.enc)).cost+
      (mode false i.p i.q i.count (bc.machine BlockCipher.Alg.dec)).cost := by
    have heq : (impl i.p i.q i.count bc).machine Cipher.Alg.enc = _ := show _ = mode true _ _ _ _ from rfl
    have hdq : (impl i.p i.q i.count bc).machine Cipher.Alg.dec = _ := show _ = mode false _ _ _ _ from rfl
    simp only [Cipher.cost,Machine.cost,heq,hdq];ring
  rw [h']
  exact (Nat.add_le_add he' hd').trans (by rw [← Nat.add_mul];exact Nat.mul_le_mul_right _ (h i))

end Foundations.CBCChain
