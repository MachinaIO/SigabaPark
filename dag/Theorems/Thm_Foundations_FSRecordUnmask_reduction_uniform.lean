import Definitions.Def_Foundations_FSRecordUnmask

open Foundations
open Cslib SigabaNeo ROM DLog SigmaProtocol SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo
open RSAHashWires RSAHashStages ShamirRoot GQTape SchnorrM.SchnorrImpl
open Foundations.FSRecordUnmask

theorem Foundations.FSRecordUnmask.reduction_uniform  (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (coins B secret : ℕ) (cap : 2^p.chalLen≤P.q)
    (u e : U P.p) (f : FSElGamalBatch.Fork P) (key : (u : ZMod P.p)=Schnorr.gen P^secret) (masked : f.e=(e : ZMod P.p))
    (valid : FSElGamalBatch.Valid P p coins f) (fit : (encodeTuple [FSRecordUnmask.input P p f,word P.width u,word P.width e]).length≤B) :
    (FSRecordUnmask.machine P p coins B).run (encodeTuple [FSRecordUnmask.input P p f,word P.width u,word P.width e])=
      PMF.pure (encodeTuple [Schnorr.grp P (FSElGamalBatch.decrypt P secret f).val]) := by sorry
