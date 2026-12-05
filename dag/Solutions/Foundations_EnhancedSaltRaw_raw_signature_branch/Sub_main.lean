import Definitions.Def_Foundations_EnhancedSaltRaw

open Foundations Foundations.EnhancedSaltRaw SigabaNeo Cslib SaltedTargetRelay EnhancedSaltBridge
open Foundations.SaltedNativeBridge (signer)
open Foundations.SaltedRawSecurity (pick base)
open Foundations.MerkleSlotExtraction (test)

theorem solution (p : TCRHash.Params) (h : Impl TCRHash.sig) (b : Signature.Params) (s : Impl Signature.sig)
    (sk : W) (D : Machine) (B Q : ℕ) [NeZero Q] (hk : p.keyLen≤B) (ht : D.time≤B)
    (eval : ∀ r m, r.length=p.keyLen → TCRHash.IsMsg p m →
      D.run (encodeTuple [m,r])=PMF.pure (NativeSaltedSignature.digest p h r m))
    (domain : ∀ r m,r.length=p.keyLen → TCRHash.IsMsg p m →
      Signature.IsMsg b ((NativeSaltedSignature.digest p h) r m))
    (V : W → W → Bool) (A : Machine 1) (x : W) (hw : A.time≤B) (hq : ∀ z∈(A.runWith (honest p (fun r m => signer b s sk (NativeSaltedSignature.digest p h r m))) x []).support, z.2.length≤Q) :
    let H := NativeSaltedSignature.digest p h
    let sign := fun r m => signer b s sk (H r m)
    let μ := A.runWith (honest p sign) x []
    let R := SaltedReducerGame.reducer false B p.keyLen D p.msgLens.toList A (s.machine Signature.Alg.sign).time
    let forg := (R.runWith (Signature.signOracle b s none sk) x []).map (fun z => (z.1,z.2.map Prod.fst))
    let C := EnhancedSaltTarget.forger p sign (pick <$> A.machine.runOracle A.time x) Q
    (μ.map (test (valid p H V))) true ≤ (forg.map (test (base b V))) true +
      (Q:ENNReal)*(EnhancedSaltTarget.game p h C) true := by
  exact Foundations.EnhancedSaltRaw.security p h b s sk D B Q hk ht eval domain V A x hw hq
