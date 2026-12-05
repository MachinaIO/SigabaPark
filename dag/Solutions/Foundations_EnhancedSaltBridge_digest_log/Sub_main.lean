import Definitions.Def_Foundations_EnhancedSaltBridge

open Foundations Foundations.EnhancedSaltBridge SigabaNeo Cslib SaltedTargetRelay
open Foundations.SaltedNativeBridge (signer)

theorem solution (p : TCRHash.Params) (b : Signature.Params) (s : Impl Signature.sig) (sk : W)
    (D : Machine) (H : W → W → W) (eval : ∀ r m, r.length=p.keyLen → TCRHash.IsMsg p m →
      D.run (encodeTuple [m,r])=PMF.pure (H r m))
    (domain : ∀ r m,r.length=p.keyLen → TCRHash.IsMsg p m → Signature.IsMsg b (H r m))
    (B : ℕ) (hk : p.keyLen≤B) (ht : D.time≤B) (A : Machine 1) (x : W) :
    let R := SaltedReducerGame.reducer false B p.keyLen D p.msgLens.toList A (s.machine Signature.Alg.sign).time
    ((R.runWith (Signature.signOracle b s none sk) x []).map (fun z => (z.1,z.2.map Prod.fst))) =
    (A.runWith (honest p (fun r m => signer b s sk (H r m))) x []).bind fun z =>
      ((SaltedForgeryTape.extract false B D).run z.1).map fun v => (v,messages H z.2) := by
  exact Foundations.EnhancedSaltBridge.run p b s sk D H eval domain B hk ht A x
