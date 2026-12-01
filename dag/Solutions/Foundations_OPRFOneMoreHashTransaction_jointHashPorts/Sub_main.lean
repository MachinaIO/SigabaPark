import Definitions.Def_Foundations_OPRFOneMoreHashTransaction

open Foundations Foundations.OPRFOneMoreHashTransaction
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ROM
open Cascade.PacketChain Cascade.PacketRoute Yao.PrepWriter FSCacheTape
open OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreCacheTapes OPRFOneMoreFirstCache OPRFOneMoreBankExecution OPRFOneMoreOutputTape
variable {G : Type} [DecidableEq G]

theorem solution (C : Codec G ROM.Word) (B m n w ell : ℕ) (width : ∀ v,(C.group v).length=w)
    (T : ROM.Table) (s : Cache ROM.Word G ROM.Word) (rep : Represents C.group T s) (cover : Covered s)
    (x : ROM.Word) (g v : G) (xs : List G) (hm : T.length≤m) (hx : x.length≤n) (ht : (wire T).length≤n)
    (hd : s.second.length≤m) (hl : ell≤n) (hk : (secondKey C.group x v).length≤n) (ht2 : (wire (secondTable C.group s)).length≤n)
    (hi : (encodeTuple [encodeTuple [x,wire T,unary s.first.length,words C (g::xs)],
      x,C.group v,wire (secondTable C.group s),output C s]).length≤B) :
    let r := next C s T x g xs
    (stage B m n w ell).M.run (encodeTuple [encodeTuple [x,wire T,unary s.first.length,words C (g::xs)],
      x,C.group v,wire (secondTable C.group s),output C s]) =
      (secondLaw (uniformWord ell) r.cache x v).map (fun z => encodeTuple
        [encodeTuple [encodeTuple [z.1,wire (secondTable C.group z.2)],output C z.2],wire r.table,unary r.cache.first.length,words C r.bank]) := by
  exact Foundations.OPRFOneMoreHashTransaction.native C B m n w ell width T s rep cover x g v xs hm hx ht hd hl hk ht2 hi
