import Definitions.Def_Foundations_OPRFOneMoreTargetHash

open Foundations Foundations.OPRFOneMoreTargetHash
open SigabaNeo SigabaNeo.Tape.Prog Cslib ROM OPRFOneMoreTapeView OPRFOneMoreTargetDriver
open OPRFOneMoreClient OPRFOneMoreDriverLayout OPRFOneMoreDriverPorts
open OPRFOneMoreFirstCache OPRFOneMoreCacheTapes OPRFOneMoreOutputTape FSCacheTape
open Cascade.PacketChain Cascade.PacketRoute OPRFOneMoreNativePorts
variable {G : Type} [DecidableEq G]

theorem solution (C : Codec G Word) (R : BLSRecognition.Message C.group) (B m n w ell : ℕ)
    (U : PMF G) (power : G → G) (width : ∀ v,(C.group v).length=w)
    (T : ROM.Table) (s : Cache Word G Word) (rep : Represents C.group T s) (cover : Covered s)
    (x : Word) (g v : G) (xs : List G) (hm : T.length ≤ m) (hx : x.length ≤ n) (ht : (wire T).length ≤ n)
    (hd : s.second.length ≤ m) (hl : ell ≤ n) (hk : (secondKey C.group x v).length ≤ n) (ht2 : (wire (secondTable C.group s)).length ≤ n)
    (l : Ledger G) (q : Word) (valid : decode C 1 q=some (.inr (.inl (x,v))))
    (hi : (encodeTuple [store C T s (g::xs),q]).length ≤ B) :
    let r := OPRFOneMoreHashTransaction.next C s T x g xs
    ROMStatefulDriver.host (plan C R B m n w ell) w (oracle C U power) (1,q) (store C T s (g::xs),l) =
      (OPRFOneMoreClient.secondLaw (uniformWord ell) r.cache x v).map (fun z => (z.1,store C r.table z.2 r.bank,l)) := by
  exact Foundations.OPRFOneMoreTargetHash.second C R B m n w ell U power width T s rep cover x g v xs hm hx ht hd hl hk ht2 l q valid hi
