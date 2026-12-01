import Definitions.Def_Foundations_FDHAdaptiveReplay

open Foundations FDHAdaptiveReplay
open Classical SigabaNeo Cslib ROM FDHMachineStrategy FDHAdaptiveJournal
open FDHGeneratedKeyGame FDHSignatureExperiment FDHWholeOracle

/-- The generated-key ROM forgery indicator has the exact law of a bounded reveal-tree replay using the native machine coins and keys in the support of the real generator. -/
theorem solution {I X Y : Type} [DecidableEq I] (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (A : Machine 2) (c : Values h → Word × Word → Codec I X Y)
    (ys : Values h → Word × Word → I → Y) (v : Values h → Word × Word → I → X)
    (root : Word → Option X) (test : Values h → Word × Word → I → X → Bool)
    (bad : I × X) (enc : I → Word) (inj : Function.Injective enc)
    (localLaws : ∀ f k,k∈(eval h f (keys i p)).support →
      (∀ x,Signature.IsMsg p x ↔ ((c f k).message x).isSome) ∧
      (∀ x j,(c f k).message x=some j → enc j=x) ∧
      (∀ x,(c f k).hash (ys f k) x=read h f (true,x)) ∧
      (∀ x j,(c f k).message x=some j →
        eval h f (first i Signature.Alg.sign p [k.2,x])=PMF.pure ((c f k).signature (v f k j))) ∧
      (∀ m s,eval h f (first i Signature.Alg.verify p [k.1,m,s])=
        PMF.pure (encBit (verify (c f k).message root (test f k) m s))) ∧
      (∀ x,(c f k).candidate x=(parse (c f k).message root x).getD bad) ∧ test f k bad.1 bad.2=false) :
    (ROMSignature.forgeExp h p i none A).map (fun z => decide (Signature.Wins p z)) =
      (Probability.PMF.pi (fun _ : Address h.maxInput => Probability.PMF.uniformOfFintype (BitString h.outLen))).bind
      fun f => (eval h f (keys i p)).bind fun k => (uniformWord A.time).map fun coins =>
        RSAFDHMachineGame.checked (fun j x => test f k j x=true)
          (RevealInversion.run (strategy (c f k) A (encodeTuple [Signature.paramsWord p,k.1]) coins)
            (ys f k) (fun j => some (v f k j)) (A.time+1) []) := by
  exact FDHAdaptiveReplay.replay h p i A c ys v root test bad enc inj localLaws
