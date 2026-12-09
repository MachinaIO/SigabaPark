import Definitions.Def_Foundations_CTR_Impl
import Definitions.Def_Foundations_Impl_PRPSwitch
import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff

/-! The keyed three-round Feistel experiment with the given Foundations PRF
evaluator. The adversary runs on the public block-cipher parameter word and
receives one 2n-bit string per valid query through a typed two-half codec. -/
namespace Foundations.FeistelThreeGame
open SigabaNeo Cslib Crypto.LubyRackoff

def params (s k n : ℕ) : PRF.Params := ⟨s,k,n,n⟩
def bcParams (u k n : ℕ) : BlockCipher.Params := ⟨u,3*k,n+n⟩

noncomputable def round (s k n : ℕ) (I : Impl PRF.sig) (key : BitString k) (x : BitString n) :=
  PRF.wordFun n (CTRI.outF (I.machine PRF.Alg.eval)
    (encodeTuple [PRF.paramsWord (params s k n),PRF.funWord key,PRF.funWord x]))

theorem round_run (s k n : ℕ) (I : Impl PRF.sig) (hf : PRF.WellFormed (params s k n) I)
    (key : BitString k) (x : BitString n) :
    PRF.eval (params s k n) I (PRF.funWord key) (PRF.funWord x) =
      PMF.pure (PRF.funWord (round s k n I key x)) := by
  let y := CTRI.outF (I.machine PRF.Alg.eval)
    (encodeTuple [PRF.paramsWord (params s k n),PRF.funWord key,PRF.funWord x])
  have h : PRF.eval (params s k n) I (PRF.funWord key) (PRF.funWord x) = PMF.pure y :=
    CTRI.eval_eq_outF .. 
  have hy : y.length = n := hf (PRF.funWord key) (PRF.funWord x) (PRF.funWord_length key) (PRF.funWord_length x) y (by rw [h];simp)
  rw [h]
  change PMF.pure y = PMF.pure (PRF.funWord (PRF.wordFun n y))
  rw [← hy,PRF.funWord_wordFun]

def halves (n : ℕ) : BitString n × BitString n ≃ BitString (n+n) :=
  (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) Bool).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))

def codec (n : ℕ) : OracleCodec (Fin 1) (BitString n × BitString n) (fun _ => BitString n × BitString n) :=
  (PRPSwitch.codec (n+n)).comap (halves n) (fun _ => (halves n).toEmbedding)

noncomputable def observer (u k n : ℕ) (A : Machine 1) : Crypto.PRF.Adversary (BitString n × BitString n) (BitString n × BitString n) :=
  show ProbOracleComp (fun _ : BitString n × BitString n => BitString n × BitString n) Bool from
  (fun w => decide (w = [true])) <$> (codec n).adapt (A.machine.runOracle A.time (BlockCipher.paramsWord (bcParams u k n)))

theorem calls (u k n : ℕ) (A : Machine 1) : (observer u k n A).IsQueryBounded A.time := by
  have h := (codec n).isQueryBounded_adapt (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time
    (BlockCipher.paramsWord (bcParams u k n))).1
  unfold observer
  rw [← bind_pure_comp]
  exact OracleComp.IsCostBounded.bind h (fun _ => .pure _ 0)

theorem bound (u s k n : ℕ) (I : Impl PRF.sig) (A : Machine 1) :
    let F := round s k n I
    let D := observer u k n A
    (Crypto.PRP.advantage (feistel3Cipher F) D : ℝ) ≤
      ∑ j ∈ Finset.range 3, (Crypto.PRF.advantage F (feistel3Reduction F j D) : ℝ) +
      (2*(A.time.choose 2 : ℝ)*(2^n : ℝ)⁻¹ + (A.time.choose 2 : ℝ)*((2^n : ℝ)⁻¹)^2) := by
  simpa using prpAdvantage_feistel3Cipher_le (round s k n I) (calls u k n A)

end Foundations.FeistelThreeGame
