import Definitions.Def_Foundations_SaltedNativeBridge

open Foundations Foundations.SaltedNativeBridge SigabaNeo Cslib SaltedTargetRelay
open Foundations.RandomizedDigestSign (input)
open Foundations.SaltedAdaptiveSecurity (messages)

theorem solution (p : TCRHash.Params) (b : Signature.Params) (s : Impl Signature.sig) (sk : W)
    (D : Machine) (H : W → W → W) (eval : ∀ r m, r.length=p.keyLen → TCRHash.IsMsg p m →
      D.run (encodeTuple [m,r])=PMF.pure (H r m))
    (domain : ∀ r m,r.length=p.keyLen → TCRHash.IsMsg p m → Signature.IsMsg b (input H r m))
    (B : ℕ) (hk : p.keyLen≤B) (ht : D.time≤B) (A : Machine 1) (x : W) :
    let R := SaltedReducerGame.reducer true B p.keyLen D p.msgLens.toList A (s.machine Signature.Alg.sign).time
    ((R.runWith (Signature.signOracle b s none sk) x []).map (fun z => (z.1,z.2.map Prod.fst))) =
    (A.runWith (honest p (fun r m => signer b s sk (input H r m))) x []).bind fun z =>
      ((SaltedForgeryTape.extract true B D).run z.1).map fun v => (v,messages H z.2) := by
  exact Foundations.SaltedNativeBridge.run p b s sk D H eval domain B hk ht A x
