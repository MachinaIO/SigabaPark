import Definitions.Def_Foundations_ROMPRF
import Definitions.Def_Foundations_ROMSignature
import Definitions.Def_Foundations_ROMPKE
import Definitions.Def_Foundations_ROMNIZK
import Definitions.Def_Foundations_KDF

/-! # ROM lifts of the existing primitive games
Each lift retains the plain primitive's parameter type, signatures, proposition indices and
cost weights. The fixed-input PRF and finite-set KDF here correspond to the plain PRF and KDF.
Chapter 8 separately permits bounded variable-length PRF inputs and correlated KDF leakage.
Every security game here assumes an idealized random oracle. -/
namespace Foundations.ROMLifts
open SigabaNeo ROM

def signature (h : ROM.Params) (p : Signature.Params) : Lift (Foundations.Signature p) where
  oracle _ := h
  prop j t i := if (Fin.val (n := 2) j) = 0 then ROMSignature.Correct h t i else ROMSignature.Secure h t i
  cost _ := ROMSignature.cost

def strongSignature (h : ROM.Params) (p : Signature.Params) : Lift (StronglySecureSignature p) where
  oracle _ := h
  prop j t i := if (Fin.val (n := 2) j) = 0 then ROMSignature.Correct h t i else ROMSignature.StronglySecure h t i
  cost _ := ROMSignature.cost

def qSignature (h : ROM.Params) (q : ℕ) (p : Signature.Params) : Lift (QTimeSignature q p) where
  oracle _ := h
  prop j t i := if (Fin.val (n := 2) j) = 0 then ROMSignature.Correct h t i else ROMSignature.QTimeSecure h t i q
  cost _ := ROMSignature.cost

def strongQSignature (h : ROM.Params) (q : ℕ) (p : Signature.Params) : Lift (StronglySecureQTimeSignature q p) where
  oracle _ := h
  prop j t i := if (Fin.val (n := 2) j) = 0 then ROMSignature.Correct h t i else ROMSignature.StronglyQTimeSecure h t i q
  cost _ := ROMSignature.cost

def pkeCPA (h : ROM.Params) (p : PKE.Params) : Lift (PKECPA p) where
  oracle _ := h
  prop j t i := if (Fin.val (n := 2) j) = 0 then ROMPKE.Correct h t i else ROMPKE.CPASecure h t i
  cost _ := ROMPKE.cost

def pkeCCA (h : ROM.Params) (p : PKE.Params) : Lift (PKECCA p) where
  oracle _ := h
  prop j t i := if (Fin.val (n := 2) j) = 0 then ROMPKE.Correct h t i else ROMPKE.CCASecure h t i
  cost _ := ROMPKE.cost

def pkeOneCCA (h : ROM.Params) (p : PKE.Params) : Lift (PKE1CCA p) where
  oracle _ := h
  prop j t i := if (Fin.val (n := 2) j) = 0 then ROMPKE.Correct h t i else ROMPKE.OneCCASecure h t i
  cost _ := ROMPKE.cost

def pkeSemantic (h : ROM.Params) (p : PKE.Params) : Lift (PKESemSec p) where
  oracle _ := h
  prop j t i := if (Fin.val (n := 2) j) = 0 then ROMPKE.Correct h t i else ROMPKE.SemanticallySecure h t i
  cost _ := ROMPKE.cost

def pkeOneWay (h : ROM.Params) (p : PKE.Params) : Lift (PKEOneWay p) where
  oracle _ := h
  prop j t i := if (Fin.val (n := 2) j) = 0 then ROMPKE.Correct h t i else ROMPKE.OneWay h t i
  cost _ := ROMPKE.cost

def niProof (h : ROM.Params) (R : SigmaProtocol.Relation) (p : NIProof.Params) :
    Lift (Foundations.NIProof R p) where
  oracle _ := h
  prop j t i := if (Fin.val (n := 2) j) = 0 then ROMNIProof.Correct h R t i else ROMNIProof.Sound h R t i
  cost _ := ROMNIProof.cost

noncomputable def fixedPRF (h : ROM.Params) (p : PRF.Params) (i : ROMPRF.Implementation)
    (b : Bool) (A : Machine 2) :=
  (uniformWord p.keyLen).bind fun k =>
    runAdversary h A (ops := 1) (fun q s => if q.2.length = p.inLen then ROMPRF.challenge h p i b k q s
      else PMF.pure ([],s)) (PRF.paramsWord p) ([],empty)

def prf (h : ROM.Params) (p : PRF.Params) : Lift (Foundations.PRF p) where
  oracle _ := h
  prop j t i := if (Fin.val (n := 2) j) = 0 then ∀ k x : Word, k.length = t.keyLen → x.length = t.inLen →
    ∀ r ∈ (i.out1 h PRF.Alg.eval (PRF.paramsWord t) [k,x] empty).support, r.1.length=t.outLen
    else ∀ A : Machine 2, IndistBits t.secBits A.cost (outputsOne (fixedPRF h t i false A))
      (outputsOne (fixedPRF h t i true A))
  cost _ := ROMPRF.cost

noncomputable def finiteKDF (h : ROM.Params) (p : KDF.Params) (i : ROM.Impl KDF.sig)
    (b : Bool) (A : Machine 1) :=
  (KDF.uniformX p).bind fun x => (KDF.uniformY p).bind fun y =>
    (if b then (uniformWord p.zLen).map fun z => (z,empty)
     else i.out1 h KDF.Alg.eval (KDF.paramsWord p) [x,y] empty).bind fun t =>
      A.runWith (fun q => ROM.hash h true q.2) (encodeTuple [KDF.paramsWord p,x,t.1]) t.2

def kdf (h : ROM.Params) (p : KDF.Params) : Lift (Foundations.KDF p) where
  oracle _ := h
  prop j t i := if (Fin.val (n := 2) j) = 0 then ∀ x ∈ t.xSet, ∀ y ∈ t.ySet,
    prob (i.out1 h KDF.Alg.eval (KDF.paramsWord t) [x,y] empty) (fun r => r.1.length=t.zLen) = 1
    else ∀ A : Machine 1, IndistBits t.secBits A.cost (outputsOne (finiteKDF h t i false A))
      (outputsOne (finiteKDF h t i true A))
  cost _ i := i.cost [KDF.Alg.eval]
end Foundations.ROMLifts
