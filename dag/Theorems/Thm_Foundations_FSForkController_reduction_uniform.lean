import Definitions.Def_Foundations_FSForkController

open Foundations
open Cslib SigabaNeo ROM SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM
open ShamirRoot Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter FSChallengeSplice
open Cslib.Probability
open Foundations.FSForkController

theorem Foundations.FSForkController.reduction_uniform  {r ℓ : ℕ} (B : ℕ) (j : Option (Fin r)) (val state : ROM.Word) (a b : Fin r → BitString ℓ)
    (fit : (encodeTuple [FSForkController.result j val,state,pack a,pack b]).length≤B) :
    (FSForkController.machine r ℓ B).M.run (encodeTuple [FSForkController.result j val,state,pack a,pack b])=
      PMF.pure (encodeTuple [encodeTuple [state,pack (j.elim b (fun i => Forking.splice i a b))],FSForkController.result j val,pack a,pack b]) := by sorry
