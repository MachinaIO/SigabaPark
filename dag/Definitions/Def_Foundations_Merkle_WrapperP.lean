import Definitions.Def_Foundations_GlueP_Bounded
import Definitions.Def_Foundations_MerkleDamgard_WrapperT
import Definitions.Def_Foundations_MerkleTree_WrapperT

/-!
# Polynomial preparation and truncation for the two Merkle reductions

On a compression challenge with public setup string Λ, the preparation forms the
adversary's challenge and retains Λ for post-processing. Its explicit bound is
quadratic in the two public parameter word lengths and the setup output bound.
The truncator accepts arbitrary adversary outputs. Both reductions expose the
remaining post-processing machine cost as a separate factor.
-/

namespace Foundations.MerkleWrapP
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP

def prepCore (w : List Bool) (B : ℕ) : Prog 42 :=
  putW 3 w ⨾ .prim (.copy 4 2) ⨾ frmL 5 B [3,4] ⨾ frmL 41 B [5,2]

theorem lf_prepCore (w : List Bool) (B : ℕ) : (prepCore w B).LoopFree :=
  ⟨loopFree_putW _ _, trivial, lf_frmL _ _ _, lf_frmL _ _ _⟩

theorem cf_prepCore (w : List Bool) (B : ℕ) : (prepCore w B).CoinFree := by
  have h := coinFree_putW (3 : Fin 42) w
  have h1 := cf_frmL 5 B [3,4]
  have h2 := cf_frmL 41 B [5,2]
  simp only [Prog.CoinFree] at *
  simp [prepCore, Prog.coinFreeB, *]

/-- One bound suffices for parsing, inner framing and outer framing. -/
def cap (v w : List Bool) (T : ℕ) := 2 * (v.length + w.length + T) + 3

noncomputable def prep (v w : List Bool) (T : ℕ) : Machine :=
  parseM [1,2] (prepCore w (cap v w T)) (cap v w T) (cap v w T)

theorem run_prep (v w l : List Bool) (T : ℕ) (hl : l.length ≤ T) :
    (prep v w T).run (encodeTuple [v,l]) = PMF.pure (encodeTuple [encodeTuple [w,l],l]) := by
  let B := cap v w T
  have h1 : w.length ≤ B := by dsimp [B,cap]; omega
  have h2 : l.length ≤ B := by dsimp [B,cap]; omega
  have hi : (encodeTuple [w,l]).length ≤ B := by
    rw [StreamCipher.length_encodeTuple_two]; dsimp [B,cap]; omega
  rw [prep, run_parseM _ (by unfold Reserved; decide) _ (lf_prepCore _ _) (cf_prepCore _ _) _ _ _
    rfl (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> unfold cap <;> omega)
    (by rw [StreamCipher.length_encodeTuple_two]; unfold cap; omega)]
  congr 1
  change run (prepCore w B) _ 41 = _
  simp only [prepCore, run_seq, run_putW, run_prim, Prim.apply]
  rw [run_frmL_full 5 B [3,4] _ (by decide) (by decide) (by
    intro i hi'; simp at hi'; rcases hi' with rfl | rfl <;>
      simp [ld, updApp, Function.update_apply, h1, h2])]
  rw [run_frmL 41 B [5,2] _ (by decide) (by decide) (by
    intro i hi'; simp at hi'; rcases hi' with rfl | rfl <;>
      simp [clrL, ld, updApp, Function.update_apply, h2, hi])]
  simp [clrL, ld, updApp, Function.update_apply]

theorem cost_prep (v w : List Bool) (T : ℕ) :
    (prep v w T).cost ≤ KM * (40 * cap v w T + w.length + 20)^2 := by
  apply (cost_parseM_le [1,2] (lf_prepCore w _) _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [prepCore, pcount, pcount_putW, pcount_frmL]; omega

theorem deterministic_prep (v w : List Bool) (T : ℕ) : (prep v w T).Deterministic :=
  Kit.deterministic_machineC (.prog (parseP [1,2] (prepCore w (cap v w T)) (cap v w T))) (by
    change (parseP [1,2] (prepCore w (cap v w T)) (cap v w T)).CoinFree
    have h := cf_rdL (0 : Fin 42) 39 (cap v w T) [1,2]
    have h' := cf_prepCore w (cap v w T)
    simp only [Prog.CoinFree] at *
    simp [parseP, Prog.coinFreeB, *]) _ _ _

/-- Concrete cost coefficient multiplying the adversary and post-processor costs. -/
def factor (v w : List Bool) (T N b : ℕ) :=
  250000000000 * (KM * (40 * cap v w T + w.length + 20)^2) *
    (4*N + 15921400) * (500000 * ((KM + 6 * 3^42 * 65 * 241) * (3*b+6)^2))

noncomputable def wrap (v w : List Bool) (T N b : ℕ) (Q A : Machine) : Machine :=
  Carry.carry (prep v w T) (A.andThenLin (truncMP b)) Q N

theorem cost_wrap (v w : List Bool) (T N b : ℕ) (Q A : Machine) :
    (wrap v w T N b Q A).cost ≤ factor v w T N b * Q.cost * A.cost := by
  have hp := cost_prep v w T
  have ht := cost_truncMP b
  have h := Carry.cost_carry_le (prep v w T) (A.andThenLin (truncMP b)) Q N
  refine h.trans ?_
  unfold Carry.carryFactor Carry.onFirstFactor factor
  calc _ ≤ _ := Nat.mul_le_mul
         (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)))
         ((Machine.cost_andThenLin_le_mul A _).trans (Nat.mul_le_mul_left _ ht))
       _ = _ := by ring

end Foundations.MerkleWrapP

namespace Foundations.MerkleDamgard
open SigabaNeo SigabaNeo.Tape
variable (q : Params) (k secBits : ℕ)

noncomputable def wrapperP (implh : Impl CRHash.sig) (Q A : Machine) : Machine :=
  MerkleWrapP.wrap (hPw q k) (mdPw q secBits) (setupTime implh)
    (carryBound q secBits (setupTime implh)) (outBound q) Q A

theorem isReduction_wrapperP (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool)
    (Q : Machine) (hQ : PostSpecB q k implh f Q) (A : Machine) :
    IsReduction q k secBits implh f A (wrapperP q k secBits implh Q A) := by
  intro Λ hΛ
  have hT := length_le_of_mem_setup _ implh Λ hΛ
  have e0 : CRHash.paramsWord (hParams q k) = hPw q k := rfl
  rw [e0, wrapperP, MerkleWrapP.wrap, Carry.run_carry_tuple _ _ _ _ _ _ [Λ]
    (MerkleWrapP.run_prep _ _ Λ _ hT)
    (by rw [StreamCipher.length_encodeTuple_two, StreamCipher.length_encodeTuple_two,
      carryBound]; omega)]
  have e : mdPw q secBits = CRHash.paramsWord (mdParams q secBits) := rfl
  rw [← e, Machine.run_andThenLin, PMF.bind_bind, ← PMF.bind_pure_comp]
  congr 1
  funext w
  rw [GlueP.run_truncMP, PMF.pure_bind, hQ Λ hΛ _ (length_cut_le q w), post_cut]
  rfl

end Foundations.MerkleDamgard

namespace Foundations.MerkleTree
open SigabaNeo SigabaNeo.Tape
variable (q : Params) (k secBits : ℕ)

noncomputable def wrapperP (implh : Impl CRHash.sig) (Q A : Machine) : Machine :=
  MerkleWrapP.wrap (hPw q k) (adsPw q secBits) (MerkleDamgard.setupTime implh)
    (carryBound q secBits (MerkleDamgard.setupTime implh)) (outBound q) Q A

theorem isReduction_wrapperP (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool)
    (Q : Machine) (hQ : PostSpecB q k implh f Q) (A : Machine) :
    IsReduction q k secBits implh f A (wrapperP q k secBits implh Q A) := by
  intro Λ hΛ
  have hT := MerkleDamgard.length_le_of_mem_setup _ implh Λ hΛ
  have e0 : CRHash.paramsWord (hParams q k) = hPw q k := rfl
  rw [e0, wrapperP, MerkleWrapP.wrap, Carry.run_carry_tuple _ _ _ _ _ _ [Λ]
    (MerkleWrapP.run_prep _ _ Λ _ hT)
    (by rw [StreamCipher.length_encodeTuple_two, StreamCipher.length_encodeTuple_two,
      carryBound]; omega)]
  have e : adsPw q secBits = ADS.paramsWord (adsParams q secBits) := rfl
  rw [← e, Machine.run_andThenLin, PMF.bind_bind, ← PMF.bind_pure_comp]
  congr 1
  funext w
  rw [GlueP.run_truncMP, PMF.pure_bind, hQ Λ hΛ _ (length_cut_le q w), post_cut]
  rfl

end Foundations.MerkleTree
