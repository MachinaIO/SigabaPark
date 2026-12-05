import Definitions.Def_Foundations_DeterministicCounterSwitch
import Definitions.Def_Foundations_DeterministicCounterMachine

/-! # Deterministic counter mode from a block cipher
Boneh–Shoup §4.4.4.1, equation (4.23). One branch of the two stream-cipher
hybrids gives a block-cipher adversary. The switching term uses the number
of scheduled block evaluations, for messages up to the specified limit. -/
namespace Foundations.DeterministicCounter.Security
open SigabaNeo Cslib PRFOutputBlocks

noncomputable def branch (u s w k n t : ℕ) (ht : t ≤ 2^n) (A : Machine 1) (b : Bool) :=
  let p := PRPSwitch.prfParams 0 k n
  let e := counters n t ht
  Reduction.red s p t e (StreamCipher.red (StreamCipher.handlerKit u s k (t*n)) StreamCipher.ReductionPost.postKit b A)

noncomputable def bcAdv (p : BlockCipher.Params) (E : Impl BlockCipher.sig) (B : Machine 1) : ℝ :=
  |outputsOne (BlockCipher.bcExp p (BlockCipher.realPerm p E) B) -
   outputsOne (BlockCipher.bcExp p (BlockCipher.idealPerm p) B)|

theorem bound (u s w k n t : ℕ) (ht : t ≤ 2^n) (E : Impl BlockCipher.sig)
    (hc : BlockCipher.Correct (PRPSwitch.bcParams w k n) E) (A : Machine 1) :
    let p := PRPSwitch.prfParams 0 k n
    let c := cipher u s p (PRPSwitch.prfImpl w 0 k n E) t ht
    let q := StreamCipher.params u k (t*n)
    ∃ b : Bool, |outputsOne (Cipher.ssExp q c false A) - outputsOne (Cipher.ssExp q c true A)| ≤
      2*bcAdv (PRPSwitch.bcParams w k n) E (branch u s w k n t ht A b) + (t:ℝ)^2/2^n ∧
      (branch u s w k n t ht A b).cost ≤
        Reduction.factor s p t (counters n t ht) *
        (StreamCipher.ReductionUniform.redK*(u+s+k+t*n+1)^StreamCipher.ReductionUniform.redD)*A.cost := by
  let p := PRPSwitch.prfParams 0 k n
  let f := PRPSwitch.prfImpl w 0 k n E
  let e := counters n t ht
  let g := generator s p f t ht
  let c := cipher u s p f t ht
  let q := StreamCipher.params u k (t*n)
  let K := StreamCipher.handlerKit u s k (t*n)
  let P := StreamCipher.ReductionPost.postKit
  let D := fun b => StreamCipher.red K P b A
  let V := fun b => bcAdv (PRPSwitch.bcParams w k n) E (branch u s w k n t ht A b)
  have hf := (PRPSwitch.blockCipher_prf 0 w k n E hc).2.2.1
  have hm : ∀ m, Cipher.IsMsg q m → m.length ≤ (params s p t).outLen := fun _ h => StreamCipher.isMsg_params.mp h
  have h := StreamCipher.ssAdv_le q (params s p t) g c (stream_law u s p f t ht hf)
    (Generator.wellFormed s p f t e hf) rfl hm A D (fun b => StreamCipher.reductionLaw_red K P hm b A)
  have hb (b : Bool) :
      |(D b).acceptProb (PRG.realInstance (params s p t) g) - (D b).acceptProb (PRG.idealInstance (params s p t))| ≤
      V b + (t.choose 2 : ℝ)/2^n := Switch.block_bound s 0 w k n t e (D b) E hc
  have h' := h.trans (add_le_add (hb false) (hb true))
  have hcost (b : Bool) : (branch u s w k n t ht A b).cost ≤
      Reduction.factor s p t e * (StreamCipher.ReductionUniform.redK*(u+s+k+t*n+1)^StreamCipher.ReductionUniform.redD)*A.cost := by
    rw [Nat.mul_assoc]
    apply (Reduction.red_cost s p t e (D b)).trans
    apply Nat.mul_le_mul_left
    exact (StreamCipher.cost_red_le K P b A).trans (Nat.mul_le_mul_right _
      (StreamCipher.ReductionUniform.redFactor_handlerKit_le u s k (t*n) b))
  have ht' := div_le_div_of_nonneg_right (PRPSwitch.choose_two_le t) (by positivity : 0 ≤ (2:ℝ)^n)
  have he : (t:ℝ)^2/2/2^n = ((t:ℝ)^2/2^n)/2 := by ring
  rw [he] at ht'
  change ∃ b, |outputsOne (Cipher.ssExp q c false A) - outputsOne (Cipher.ssExp q c true A)| ≤ 2*V b + _ ∧ _
  by_cases hv : V false ≤ V true
  · exact ⟨true,by linarith,hcost true⟩
  · exact ⟨false,by linarith,hcost false⟩

theorem secure_bits (u s v w k n t : ℕ) (ht : t ≤ 2^n) (E : Impl BlockCipher.sig)
    (hc : BlockCipher.Correct (PRPSwitch.bcParams w k n) E)
    (hs : BlockCipher.Secure (PRPSwitch.bcParams w k n) E)
    (hswitch : 2^(v+2)*PRPSwitch.redC v k n ≤ 2^w) (hn : 2*v+3 ≤ n)
    (hgen : 2^s*Reduction.factor s (PRPSwitch.prfParams v k n) t (counters n t ht) ≤ 2^v)
    (hcipher : 2^(u+2)*(2*StreamCipher.ReductionUniform.redK*
      (u+s+k+t*n+1)^StreamCipher.ReductionUniform.redD) ≤ 2^s) :
    Cipher.SemanticallySecure (StreamCipher.params u k (t*n))
      (cipher u s (PRPSwitch.prfParams v k n) (PRPSwitch.prfImpl w v k n E) t ht) := by
  obtain ⟨_,_,hf,h⟩ := PRPSwitch.blockCipher_prf v w k n E hc
  apply secure_of_generator _ _ _ _ _ _ hf _ hcipher
  exact Reduction.secure _ _ _ _ _ hf (h hs hswitch hn) hgen

end Foundations.DeterministicCounter.Security
