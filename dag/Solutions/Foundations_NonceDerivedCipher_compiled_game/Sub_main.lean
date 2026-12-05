import Definitions.Def_Foundations_NonceDerivedGame

open Foundations Foundations.NonceDerivedCipher SigabaNeo Cslib

theorem solution (s : ℕ) (F : PRF.Params) (E : Cipher.Params)
    (I : Impl PRF.sig) (J : Impl Cipher.sig) (det : (J.machine Cipher.Alg.enc).Deterministic)
    (hf : PRF.WellFormed F I) (hlen : F.outLen = E.keyLen) (hc : Cipher.Correct E J) :
    let M := impl s F E I J det
    let p := params s F E
    NonceCipher.Correct p M ∧ NonceCipher.cost M ≤ unitCost s F E I J Cipher.Alg.enc + unitCost s F E I J Cipher.Alg.dec ∧
    ∀ (b : Bool) (A : Machine 1),
      (hybrid s F E J (PRF.realFun F I) b A).map (fun z => (z.1,z.2.map (nonce F.inLen))) =
        NonceCipher.ncpaExp p M b A ∧
      hybrid s F E J (PRF.idealFun F) b A =
        A.runWith (FreshNonceHybrid.handler (NonceCounterSchedule.Game.parse p b)
          (fun _ m => Cipher.cipherLaw E J m)) (NonceCipher.paramsWord p) [] := by
  exact ⟨correct s F E I J det hf hlen hc,cost s F E I J det,
    fun b A => ⟨real s F E I J det hf b A,ideal s F E J hlen b A⟩⟩
