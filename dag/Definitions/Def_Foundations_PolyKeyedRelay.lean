import Definitions.Def_Foundations_WordHashEncoder
import Definitions.Def_Foundations_HashComposePolynomialMachine
import Definitions.Def_Foundations_ANSIRawMachine

/-! # The native polynomial hash-then-PRF reduction, Boneh–Shoup §7.3.2
Every admitted polynomial message length is supported. The concrete evaluator
runs the Mersenne-field polynomial machine on its normal parameter/key/message
frames; the relay preserves the host state and rejects malformed requests. -/
namespace Foundations.PolyKeyedRelay
open SigabaNeo Cslib KeyedMachineCompose HashComposeMachineView HashComposeMachineSwitch
open WordHashEncoder (Domain source target)
open HashComposePolynomialMachine (Key family)

def embed (K l : ℕ) : Domain (PolyHash.msgLens K l) ↪ W := Function.Embedding.subtype _

noncomputable def evaluator (K l : ℕ) (k : Key K) :=
  (ANSIRawMachine.inputM (UHF.boundParamsWord (PolyUHF.uhfParams K l)) (PRF.funWord k) (l*(K-1))).andThenLin
    (HashAuthMachine.decoded ((PolyUHF.uhfImpl K l).machine UHF.Alg.hash))

theorem eval_law (K l : ℕ) (prime : (2^K-1).Prime) (k : Key K) (q : Domain (PolyHash.msgLens K l)) :
    (evaluator K l k).run q.val=PMF.pure (family K (embed K l) k q).val := by
  have hK := PolyUHF.two_le_of_prime prime
  have hm : UHF.IsMsg (PolyHash.msgLens K l) q.val := q.property
  obtain ⟨i,hi,eq⟩ := (PolyHash.isMsg_iff hK q.val).mp hm
  rw [evaluator,Machine.run_andThenLin,ANSIRawMachine.input_law _ _ _ _ (eq ▸ Nat.mul_le_mul_right _ hi),PMF.pure_bind,HashAuthMachine.run_decoded]
  have he := PolyUHF.hash_uhf K l hK (PRF.funWord k) q.val (PRF.funWord_length _) hm
  unfold UHF.hash at he
  rw [Glue.out1_eq_map _ _ rfl] at he
  exact he

noncomputable def encoder {Y : Type} (K l T : ℕ) (prime : (2^K-1).Prime) (out : Y ↪ W) :=
  WordHashEncoder.encoder (PolyHash.msgLens K l) K T out (family K (embed K l)) (evaluator K l) (eval_law K l prime)

theorem security {Y : Type} [Fintype Y] [Nonempty Y] (K l : ℕ) (prime : (2^K-1).Prime) (out : Y ↪ W)
    (A : Machine 1) (x : W) (L bits : ℕ) (sz : ∀ y,(out y).length ≤ L) (F : PMF (Relay.WordLe K → Y))
    (prf : ∀ R : Machine 1, IndistBits bits R.cost (win (target K out) R x F)
      (win (target K out) R x (Probability.PMF.uniformOfFintype (Relay.WordLe K → Y)))) :
    let lens := PolyHash.msgLens K l
    let c := source lens out
    let μ := Probability.PMF.uniformOfFintype (Key K)
    |win c A x (composeLaw μ (family K (embed K l)) F) - win c A x (Probability.PMF.uniformOfFintype (Domain lens → Y))| ≤
      Real.sqrt ((budget (encoder K l A.time prime out) L * A.cost : ℕ)/(2:ℝ)^bits) +
      (A.time.choose 2 : ℝ)*((l+1:ℝ)/2^K) := by
  exact KeyedMachineCompose.security _ _ _ _ A x _ L bits (encoder K l A.time prime out) (fun _ => sz)
    F prf _ (by positivity) (HashComposePolynomialMachine.pair K l prime (embed K l) (fun q => q.property))

end Foundations.PolyKeyedRelay
