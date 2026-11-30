import Definitions.Def_Foundations_ROM
import Definitions.Def_Foundations_PKE

/-! # Public-key encryption games with a shared ideal hash
Boneh–Shoup Chapters 11–12 in the ideal model of §8.10. Key generation, challenge encryption,
decryption and adversary queries all update the same hash table. The decryption oracle rejects
every previous challenge ciphertext. The single-challenge variants count only accepted queries.
-/
namespace Foundations.ROMPKE
open SigabaNeo ROM
abbrev Implementation := ROM.Impl PKE.sig
variable (h : ROM.Params) (p : PKE.Params) (i : Implementation)

noncomputable def keyGen : Game (Word × Word) := do
  let keys ← i.run h PKE.Alg.keyGen (PKE.paramsWord p) []
  return (keys.getD 0 [],keys.getD 1 [])
noncomputable def enc (pk m : Word) := i.out1 h PKE.Alg.enc (PKE.paramsWord p) [pk,m]
noncomputable def dec (sk c : Word) := i.out1 h PKE.Alg.dec (PKE.paramsWord p) [sk,c]

def Correct : Prop :=
  ∀ m, PKE.IsMsg p m → ∀ k ∈ (keyGen h p i empty).support,
    ∀ c ∈ (enc h p i k.1.1 m k.2).support, ∀ r ∈ (dec h p i k.1.2 c.1 c.2).support,
      r.1 = PKE.encResult (some m)

noncomputable def encryptQuery (single b : Bool) (pk q : Word) :
    StateT (List Word × ROM.State) PMF Word := fun s =>
  if single && !s.1.isEmpty then PMF.pure ([],s) else
    match decodeArgs 2 q with
    | some [u,v] =>
      if PKE.IsMsg p u ∧ PKE.IsMsg p v ∧ u.length = v.length then
        (enc h p i pk (if b then v else u) s.2).map fun t => (t.1,t.1::s.1,t.2)
      else PMF.pure ([],s)
    | _ => PMF.pure ([],s)

noncomputable def cpaExp (single b : Bool) (A : Machine 2) :=
  (keyGen h p i empty).bind fun k =>
    runAdversary h A (ops := 1) (fun q => encryptQuery h p i single b k.1.1 q.2)
      (PKE.view p k.1.1) ([],k.2)

noncomputable def ccaExp (single b : Bool) (A : Machine 3) :=
  (keyGen h p i empty).bind fun k =>
    runAdversary h A (ops := 2) (fun q s =>
      if q.1 = PKE.encOp then encryptQuery h p i single b k.1.1 q.2 s
      else if q.2 ∈ s.1 then PMF.pure ([],s)
      else (dec h p i k.1.2 q.2 s.2).map fun r => (PKE.encResult (PKE.decodeResult p r.1),s.1,r.2))
      (PKE.view p k.1.1) ([],k.2)

def SemanticallySecure := ∀ A : Machine 2, IndistBits p.secBits A.cost
  (outputsOne (cpaExp h p i true false A)) (outputsOne (cpaExp h p i true true A))
def CPASecure := ∀ A : Machine 2, IndistBits p.secBits A.cost
  (outputsOne (cpaExp h p i false false A)) (outputsOne (cpaExp h p i false true A))
def CCASecure := ∀ A : Machine 3, IndistBits p.secBits A.cost
  (outputsOne (ccaExp h p i false false A)) (outputsOne (ccaExp h p i false true A))
def OneCCASecure := ∀ A : Machine 3, IndistBits p.secBits A.cost
  (outputsOne (ccaExp h p i true false A)) (outputsOne (ccaExp h p i true true A))

noncomputable def owGame (A : Machine 1) : PMF (Word × Word) :=
  (keyGen h p i empty).bind fun k =>
    (PKE.uniformMsg p).bind fun m =>
      (enc h p i k.1.1 m k.2).bind fun c =>
        (A.runWith (fun q => ROM.hash h true q.2)
          (encodeTuple [PKE.paramsWord p,k.1.1,c.1]) c.2).map fun r => (r.1,m)

def OneWay := ∀ A : Machine 1, WinBits p.secBits A.cost (prob (owGame h p i A) (fun r => r.1=r.2))
def cost := i.cost [PKE.Alg.keyGen,PKE.Alg.enc,PKE.Alg.dec]
end Foundations.ROMPKE
