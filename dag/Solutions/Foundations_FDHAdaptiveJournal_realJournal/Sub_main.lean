import Definitions.Def_Foundations_FDHAdaptiveJournal

open Foundations FDHAdaptiveJournal
open Classical SigabaNeo Cslib ROM FDHGeneratedKeyGame FDHMachineStrategy RevealInversion FDHSignatureExperiment

/-- At a fixed ROM table the genuine native signing and verification game scores exactly the reversed, canonically encoded journal of the adaptive reveal strategy. -/
theorem solution {I X Y : Type} (h : ROM.Params) (f : Values h) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk pk : Word) (c : Codec I X Y) (ys : I → Y) (v : I → X) (enc : I → Word)
    (domain : ∀ x,Signature.IsMsg p x ↔ (c.message x).isSome)
    (parse : ∀ x j,c.message x=some j → enc j=x)
    (hash : ∀ x,c.hash ys x=FDHWholeOracle.read h f (true,x))
    (sg : ∀ x j,c.message x=some j → eval h f (first i Signature.Alg.sign p [sk,x])=PMF.pure (c.signature (v j)))
    (verify : Word → Word → Bool)
    (good : ∀ m s,eval h f (first i Signature.Alg.verify p [pk,m,s])=PMF.pure (encBit (verify m s)))
    (A : Machine 2) :
    ((A.runWith (FDHGeneratedKeyGame.channel h f i p none sk) (encodeTuple [Signature.paramsWord p,pk]) []).bind
      (outcome h f p i pk)).map (fun z => decide (Signature.Wins p z)) =
    (A.runWith (FDHMachineStrategy.host c ys v) (encodeTuple [Signature.paramsWord p,pk]) []).map
      (fun r => accepted p verify r.1 (journal enc c.signature r.2)) := by
  exact FDHAdaptiveJournal.fixedScore h f p i sk pk c ys v enc domain parse hash sg verify good A
