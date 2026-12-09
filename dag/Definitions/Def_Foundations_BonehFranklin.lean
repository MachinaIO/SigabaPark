import Definitions.Def_Foundations_Pairing
import Definitions.Def_Foundations_ROM
import Definitions.Def_Foundations_IBE
import Definitions.Def_Foundations_KDF
import Definitions.Def_Foundations_Cipher

/-!
# Boneh–Franklin IBE in the group-valued random-oracle experiment

Boneh–Shoup v0.6, §15.6.3.1 and Theorem 15.6, pp. 649–650. Setup,
extraction, encryption and decryption below are distributional algorithms.
The identity hash caches an encoded G1 point sampled with the pairing
assumption's scalar law. Only the point is returned to a public caller.
Both public and scheme queries share the ROM table. The privacy experiment
uses the existing IBE identity and message tests and challenge parser.
The ciphertext has a typed second-source point internally and its wire format
is a pair of words. These laws specify the algorithms before machine realization.
-/
namespace Foundations.BonehFranklin
open SigabaNeo Cslib ROM
abbrev P := Pairing.Params

def readLE (w : Word) := w.foldr (fun b n => (if b then 1 else 0) + 2*n) 0

def readPoint (g : P) : Word → Pairing.BasePoint
  | true :: w => some (readLE (w.take g.curve.width), readLE (w.drop g.curve.width))
  | _ => none

noncomputable def hashPoint (g : P) (p : IBE.Params) (pub : Bool) (i : Word) :
    ROM.Game Word := fun s =>
  let logged := ROM.record pub s i
  if IBE.IsId p i then
    (memoize (fun _ => (Pairing.scalar g).map g.g1) i s.table).map
      fun r => (r.1, { logged with table := r.2 })
  else PMF.pure ([],logged)

structure Components where
  kdfParams : KDF.Params
  kdf : SigabaNeo.Impl KDF.sig
  cipherParams : Cipher.Params
  cipher : SigabaNeo.Impl Cipher.sig

noncomputable def setup (g : P) :=
  (Pairing.scalar g).map fun a => (g.smul2 a g.gen2, a)

noncomputable def extract (g : P) (p : IBE.Params) (a : ℕ) (i : Word) :
    ROM.Game Pairing.BasePoint := do
  let h ← hashPoint g p false i
  return g.curve.smul a (readPoint g h)

noncomputable def encrypt (g : P) (p : IBE.Params) (C : Components)
    (u : Pairing.TwistPoint) (i m : Word) : ROM.Game (Pairing.TwistPoint × Word) := fun s =>
  (hashPoint g p false i s).bind fun h => do
    let b ← Pairing.scalar g
    let w := g.smul2 b g.gen2
    let z := g.pair (readPoint g h.1) (g.smul2 b u)
    let k ← KDF.eval C.kdfParams C.kdf (g.encTwist w) (g.encGT z)
    let c ← Cipher.enc C.cipherParams C.cipher k m
    return ((w,c),h.2)

noncomputable def decrypt (g : P) (C : Components) (sk : Pairing.BasePoint)
    (ct : Pairing.TwistPoint × Word) : PMF Word := do
  let k ← KDF.eval C.kdfParams C.kdf (g.encTwist ct.1) (g.encGT (g.pair sk ct.1))
  Cipher.dec C.cipherParams C.cipher k ct.2

noncomputable def challenger (g : P) (p : IBE.Params) (C : Components) (b : Bool)
    (u : Pairing.TwistPoint) (a : ℕ) (q : Fin 3 × Word) :
    StateT (IBE.GameState × ROM.State) PMF Word := fun s =>
  if q.1 = 2 then liftGame (hashPoint g p true q.2) s
  else if q.1 = 0 then
    if IBE.IsId p q.2 ∧ q.2 ∉ s.1.targets then
      (extract g p a q.2 s.2).map fun r =>
        (g.curve.encPoint r.1,{s.1 with keyed := s.1.keyed ++ [q.2]},r.2)
    else PMF.pure ([],s)
  else match IBE.parsePrivate q.2 with
    | some (i,m,j,n) =>
      if s.1.challenged = false ∧ IBE.IsId p i ∧ IBE.IsId p j ∧ IBE.IsMsg p m ∧
          IBE.IsMsg p n ∧ m.length = n.length ∧ i ∉ s.1.keyed ∧ j ∉ s.1.keyed then
        (encrypt g p C u (if b then j else i) (if b then n else m) s.2).map fun r =>
          (encodeTuple [g.encTwist r.1.1,r.1.2],{s.1 with challenged := true, targets := [i,j]},r.2)
      else PMF.pure ([],s)
    | none => PMF.pure ([],s)

noncomputable def privacyExp (g : P) (p : IBE.Params) (C : Components)
    (b : Bool) (A : Machine 3) :=
  (setup g).bind fun k => A.runWith (challenger g p C b k.1 k.2)
    (encodeTuple [IBE.paramsWord p,g.encTwist k.1]) ({}, ROM.empty)

def Private (g : P) (p : IBE.Params) (C : Components) :=
  ∀ A : Machine 3, IndistBits p.secBits A.cost (outputsOne (privacyExp g p C false A))
    (outputsOne (privacyExp g p C true A))

end Foundations.BonehFranklin
