import Definitions.Def_Foundations_OPRFOneMoreDigestRelay

open Foundations Foundations.OPRFOneMoreDigestRelay
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM
open Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter ShamirRoot
open ROM FSCacheTape Cascade.RedLookup OPRFOneMoreCacheTapes OPRFOneMoreTapeView OPRFOneMoreOutputTape
open OPRFOneMoreClient
variable {G : Type} [DecidableEq G]

theorem solution (C : Codec G ROM.Word) (B m n ell : ℕ) (s : Cache ROM.Word G ROM.Word) (x : ROM.Word) (g : G)
    (hm : s.second.length≤m) (hl : ell≤n) (hx : (secondKey C.group x g).length≤n)
    (ht : (wire (secondTable C.group s)).length≤n)
    (input : (encodeTuple [secondKey C.group x g,wire (secondTable C.group s),unary (assign s (x,g)).1,
      C.group g,output C s]).length≤B) :
    (stage B m n ell).M.run (encodeTuple [secondKey C.group x g,wire (secondTable C.group s),
      unary (assign s (x,g)).1,C.group g,output C s]) =
      (secondLaw (uniformWord ell) s x g).map (fun r => encodeTuple [encodeTuple [r.1,wire (secondTable C.group r.2)],output C r.2]) := by
  exact Foundations.OPRFOneMoreDigestRelay.native C B m n ell s x g hm hl hx ht input
