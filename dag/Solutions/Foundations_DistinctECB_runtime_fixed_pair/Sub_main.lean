import Definitions.Def_Foundations_DistinctECBMachine

open Foundations SigabaNeo Cslib Foundations.DistinctECB Foundations.PRFOutputBlocks

theorem solution (s : ℕ) (p : BlockCipher.Params)
    (E : Impl BlockCipher.sig) (hc : BlockCipher.Correct p E) (t : ℕ)
    (es : Bool → Fin t ↪ BitString p.blockLen) (A : Machine) :
    let c := Runtime.impl s p t E
    let q := Runtime.params s p t
    let C := fun a => Runtime.costBound s p t (RevocationTree.Call.single (E.machine a))
    Cipher.cost c ≤ C BlockCipher.Alg.enc + C BlockCipher.Alg.dec ∧ Cipher.Correct q c ∧
    ∃ b : Bool, let B := wrapper p t (es b) A
      let real := fun d => A.acceptProb ((Cipher.cipherLaw q c (points (es d)).flatten).map (frame p t))
      |real false-real true| ≤ 2*|outputsOne (BlockCipher.bcExp p (BlockCipher.realPerm p E) B) -
        outputsOne (BlockCipher.bcExp p (BlockCipher.idealPerm p) B)| ∧
      B.cost ≤ Reduction.factor 0 (PRPSwitch.prfParams 0 p.keyLen p.blockLen) t (es b)*A.cost := by
  dsimp only
  refine ⟨?_, Runtime.correct _ _ _ hc _, ?_⟩
  · have he := Runtime.cost s p t (RevocationTree.Call.single (E.machine BlockCipher.Alg.enc))
    have hd := Runtime.cost s p t (RevocationTree.Call.single (E.machine BlockCipher.Alg.dec))
    unfold Machine.cost at he hd
    unfold Cipher.cost
    dsimp only [Runtime.impl]
    change _ ≤ _ at he hd
    simp only [Cipher.Alg.enc,Cipher.Alg.dec,BlockCipher.Alg.enc,BlockCipher.Alg.dec] at *
    omega
  · simpa only [Runtime.cipher_law] using fixed_pair p E hc t es A
