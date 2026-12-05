import Definitions.Def_Foundations_OneAssociatedPrivacyExchange

open Foundations
open SigabaNeo Cslib Turing CSM Tape Tape.Prog EtMR NonceRouteWorkspace
open OneAssociatedGame (W Params)
open OneAssociatedPrivacyRequest (fields)
open Foundations.OneAssociatedPrivacyExchange

theorem solution {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : Params) (T R : ℕ) (I : Impl MAC.sig) (k q : W) (cs : List W)
    (req flag d : W) (hq : q.length≤T) (hs : (encodeTuple cs).length≤ span T R (I.machine MAC.Alg.sign).time)
    (hr : req.length≤4*scale p T R I k+2) (hf : flag.length≤1) (hd : d.length≤T)
    (hp : fields (OneAssociatedSemantic.parse p q cs) (encodeTuple cs) = (req,encodeTuple [flag,d,encodeTuple cs])) :
    Relay.FwdRuns O (handler p T R I k) (Inline.layout q [] (encodeTuple cs))
      (fun u => (O (0,req) u).bind fun (a,v) =>
        (OneAssociatedPrivacyReply.outcome p.mac I k flag (a.take R) d (encodeTuple cs)).map (fun z => (Inline.layout q z.1 z.2,v))) := by
  exact OneAssociatedPrivacyExchange.transaction O p T R I k q cs req flag d hq hs hr hf hd hp
