import Definitions.Def_Foundations_OPRFOneMoreBankCache

open Foundations Foundations.OPRFOneMoreBankCache
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter FSCacheTape Cascade.RedLookup
open OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreCacheTapes OPRFOneMoreFirstCache OPRFOneMoreBankExecution
variable {G Y : Type} [DecidableEq G]

theorem solution (C : Codec G Y) (B m n w : ℕ) (width : ∀ v,(C.group v).length=w)
    (T : ROM.Table) (s : Cache ROM.Word G Y) (rep : Represents C.group T s) (x : ROM.Word) (g : G) (xs : List G)
    (hm : T.length≤m) (hx : x.length≤n) (ht : (wire T).length≤n)
    (hi : (encodeTuple [x,wire T,unary s.first.length,words C (g::xs)]).length≤B) :
    (stage B m n w).M.run (encodeTuple [x,wire T,unary s.first.length,words C (g::xs)]) = PMF.pure
      (match s.first.lookup x with
      | some old => encodeTuple [groupEntry C.group ((inputs s).idxOf x) old,wire T,unary s.first.length,words C (g::xs)]
      | none => let cell := groupEntry C.group s.first.length g
                encodeTuple [cell,wire ((x,cell)::T),unary (s.first.length+1),words C xs]) := by
  exact Foundations.OPRFOneMoreBankCache.transition C B m n w width T s rep x g xs hm hx ht hi
