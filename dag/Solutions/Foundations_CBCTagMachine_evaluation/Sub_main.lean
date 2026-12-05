import Definitions.Def_Foundations_CBCTagMachine

open Foundations
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM CBC CBCI CBCChain CBCTagTape MerkleBounds
open Foundations.CBCTagMachine

theorem solution (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (G : Machine)
    (k : List Bool) (hk : k.length=q.keyLen) (hn : 0<q.blockLen) (f : List Bool → List Bool)
    (hf : ∀ x : List Bool,x.length=q.blockLen → G.run (encodeTuple [pwB q,k,x]) =
      PMF.pure (MultiTapeTM.frame (f x)) ∧ (f x).length=q.blockLen)
    (xs : List (List Bool)) (hx : ∀ x ∈ xs,x.length=q.blockLen) (hl : xs.length ≤ L) :
    (machine p q L G).run (encodeTuple [Cipher.paramsWord p,k,xs.flatten]) =
      PMF.pure (encodeTuple [digest f (List.replicate q.blockLen false) xs]) := by
  exact Foundations.CBCTagMachine.law p q L G k hk hn f hf xs hx hl
