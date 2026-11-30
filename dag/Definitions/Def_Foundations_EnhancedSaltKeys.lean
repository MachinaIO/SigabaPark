import Definitions.Def_Foundations_EnhancedSaltRaw
import Definitions.Def_Foundations_SaltedKeyGame

/-! # Enhanced collision reduction averaged over native signing keys

The collision client generates the signing keys itself and returns the forged salt and message. The signature branch uses the native forgery experiment. -/
namespace Foundations.EnhancedSaltKeys
open SigabaNeo Cslib Cslib.Probability.PMF SaltedTargetRelay EnhancedSaltRaw
open SaltedNativeBridge (signer)
open SaltedRawSecurity (pick)
open SaltedKeyGame (publicWord outcome verdict generate keyLaw score)
open MerkleSlotExtraction (test)
noncomputable def challenger (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params) (s : Impl Signature.sig)
    (A : Machine 1) (Q : ℕ) [NeZero Q] : ProbOracleComp Ch (W × W) := do
  let keys ← ProbOracleComp.sample (generate b s)
  EnhancedSaltTarget.forger p (fun r m => signer b s keys.2 ((NativeSaltedSignature.digest p h) r m))
    (pick <$> A.machine.runOracle A.time (publicWord b keys.1)) Q

theorem security (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params) (s : Impl Signature.sig)
    (D : Machine) (B Q : ℕ) [NeZero Q] (hk : p.keyLen≤B) (ht : D.time≤B)
    (eval : ∀ r m,r.length=p.keyLen → TCRHash.IsMsg p m →
      D.run (encodeTuple [m,r])=PMF.pure (NativeSaltedSignature.digest p h r m))
    (domain : ∀ r m,r.length=p.keyLen → TCRHash.IsMsg p m →
      Signature.IsMsg b ((NativeSaltedSignature.digest p h) r m))
    (A : Machine 1) (hw : A.time≤B) (hq : ∀ k∈(Signature.keyGen b s).support, ∀ z∈(A.runWith (honest p (fun r m => signer b s k.2 (NativeSaltedSignature.digest p h r m))) (publicWord b k.1) []).support, z.2.length≤Q) :
    let H := NativeSaltedSignature.digest p h
    let real := (Signature.keyGen b s).bind fun k =>
      (A.runWith (honest p (fun r m => signer b s k.2 (H r m))) (publicWord b k.1) []).map
        (test (valid p H (verdict b s k.1)))
    let R := SaltedReducerGame.reducer false B p.keyLen D p.msgLens.toList A (s.machine Signature.Alg.sign).time
    real true ≤ ((Signature.forgeExp b s none R).map (test (Signature.Wins b))) true +
      (Q:ENNReal)*(EnhancedSaltTarget.game p h (challenger p h b s A Q)) true := by
  intro H real R
  let sig := fun (k : W × W) => ((R.runWith (Signature.signOracle b s none k.2) (publicWord b k.1) []).bind
    (outcome b s k.1)).map (test (Signature.Wins b))
  let tcr := fun (k : W × W) => EnhancedSaltTarget.game p h (EnhancedSaltTarget.forger p
    (fun r m => signer b s k.2 (H r m)) (pick <$> A.machine.runOracle A.time (publicWord b k.1)) Q)
  have eqs : (Signature.forgeExp b s none R).map (test (Signature.Wins b)) = (Signature.keyGen b s).bind sig := by
    rw [Signature.forgeExp,PMF.map_bind]; rfl
  have eqt : EnhancedSaltTarget.game p h (challenger p h b s A Q)=(Signature.keyGen b s).bind tcr := by
    simp only [EnhancedSaltTarget.game,challenger,ProbOracleComp.runWith_sample_bind,keyLaw,PMF.bind_bind,tcr] <;> rfl
  rw [eqs,eqt]
  unfold real
  simp only [PMF.bind_apply,← ENNReal.tsum_mul_left,← ENNReal.tsum_add]
  apply tsum_le_tsum;intro k
  by_cases support : k∈(Signature.keyGen b s).support
  case neg =>
    have zero : (Signature.keyGen b s) k=0 := by simpa using support
    simp [zero]
  have h₁ := EnhancedSaltRaw.security p h b s k.2 D B Q hk ht eval domain (verdict b s k.1) A (publicWord b k.1) hw (hq k support)
  have h₂ := score b s k.1 (R.runWith (Signature.signOracle b s none k.2) (publicWord b k.1) [])
  simpa only [mul_add,mul_left_comm (Q:ENNReal),sig,tcr] using
    mul_le_mul_of_nonneg_left (h₁.trans (add_le_add_left h₂ _)) (zero_le (a:=Signature.keyGen b s k))
end Foundations.EnhancedSaltKeys
