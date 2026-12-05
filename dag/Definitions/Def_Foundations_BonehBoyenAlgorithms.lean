import Definitions.Def_Foundations_BonehBoyen
import Definitions.Def_Foundations_Signature
import Definitions.Def_Foundations_IBE
import Definitions.Def_Foundations_PRF
import Definitions.Def_Foundations_KDF
import Definitions.Def_Foundations_Cipher

/-!
# Distributional algorithms for the strong signatures and selective IBE

Boneh–Shoup v0.6, §§15.5.4, 15.5.4.1 and 15.6.4. The first signature
uses the repository's bit-string PRF, interpreting outputs modulo q.
Its random-function hybrid therefore needs a range-conversion error.
In the second scheme β is sampled nonzero and the signer samples the
nonzero denominator, then solves for the nonce. This gives a total signer
for every secret key and message. With the book's unrestricted β, the key
β=0 has no signing nonce for m=-α. Messages and identities input to the
algebra are scalars; a fixed-length word domain must embed injectively.
All randomized laws here use ideal scalar samples. A bounded machine
implementation also has to account for its scalar sampling error.
-/
namespace Foundations.BonehBoyen
open SigabaNeo Pairing
abbrev Word := List Bool
abbrev Group := Pairing.Params

def wordNat (w : Word) := w.foldr (fun b n => (if b then 1 else 0) + 2*n) 0
def base (g : Group) (a : ℕ) := g.curve.smul a g.curve.gen
def twist (g : Group) (a : ℕ) := g.smul2 a g.gen2
def subScalar (g : Group) := DLog.ECParams.subm g.q
def inverse (g : Group) (a : ℕ) := DLog.powMod a (g.q-2) g.q

/-- Bound and behavior of a supplied encoded pairing evaluator. Its clock
and transition-table length are both charged by machine.cost. -/
structure Evaluator (g : Group) where
  machine : Machine
  deterministic : machine.Deterministic
  law : ∀ a b : Fin g.q, machine.run (encodeTuple [g.g1 a.val,g.g2 b.val]) =
    PMF.pure (g.encGT (g.pair (base g a.val) (twist g b.val)))

def pairCost {g : Group} (e : Evaluator g) := e.machine.cost

noncomputable def nonzeroScalar (g : Group) : PMF ℕ :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin (g.q-2+1))).map fun i => i.val+1

def validPoint (g : Group) : BasePoint → Bool
  | none => true
  | some (x,y) => decide (x < g.p ∧ y < g.p ∧ y^2 % g.p =
      (x^3 + g.curve.a*x + g.curve.b) % g.p ∧ g.curve.smul g.q (some (x,y)) = none)

namespace SG
structure VK where
  u : TwistPoint
  h : Ext
structure SK where
  a : ℕ
  b : ℕ
  k : Word

noncomputable def gen (g : Group) (p : PRF.Params) : PMF (VK × SK) := do
  let a ← Pairing.scalar g
  let b ← Pairing.scalar g
  let k ← uniformWord p.keyLen
  return (⟨twist g a,g.pair (base g b) g.gen2⟩,⟨a,b,k⟩)

noncomputable def sign (g : Group) (p : PRF.Params) (i : Impl PRF.sig)
    (sk : SK) (m : ℕ) : PMF (ℕ × BasePoint) := do
  if sk.a = m then return (sk.b,none)
  let z ← PRF.eval p i sk.k (g.curve.desc.encScalar m)
  let r := wordNat z % g.q
  return (r,base g (subScalar g sk.b r * inverse g (subScalar g sk.a m) % g.q))

def verify (g : Group) (v : VK) (m : ℕ) (s : ℕ × BasePoint) :=
  validPoint g s.2 && decide (s.1 < g.q ∧ g.mul (g.pair s.2 (g.add2 v.u (twist g (subScalar g 0 m))))
    (g.pow g.gtGen s.1) = v.h)
end SG

namespace BB
structure VK where
  u : TwistPoint
  v : TwistPoint
  h : Ext
structure SK where
  a : ℕ
  b : ℕ
  h : BasePoint

noncomputable def gen (g : Group) : PMF (VK × SK) := do
  let a ← Pairing.scalar g
  let b ← nonzeroScalar g
  let h := base g (← Pairing.scalar g)
  return (⟨twist g a,twist g b,g.pair h g.gen2⟩,⟨a,b,h⟩)

noncomputable def sign (g : Group) (sk : SK) (m : ℕ) : PMF (ℕ × BasePoint) := do
  let d ← nonzeroScalar g
  let r := subScalar g d (sk.a+m) * inverse g sk.b % g.q
  return (r,g.curve.smul (inverse g d) sk.h)

def verify (g : Group) (v : VK) (m : ℕ) (s : ℕ × BasePoint) :=
  validPoint g s.2 && decide (s.1 < g.q ∧ g.pair s.2 (g.add2 (g.add2 v.u (g.smul2 s.1 v.v)) (twist g m)) = v.h)
end BB

namespace Selective
structure MPK where
  u : TwistPoint
  v : TwistPoint
  w : Ext
structure MSK where
  u : BasePoint
  v : BasePoint
  w : BasePoint
structure Components where
  kp : KDF.Params
  kdf : Impl KDF.sig
  cp : Cipher.Params
  cipher : Impl Cipher.sig
structure Ciphertext where
  x : TwistPoint
  y : TwistPoint
  body : Word

noncomputable def setup (g : Group) : PMF (MPK × MSK) := do
  let a ← Pairing.scalar g
  let b ← Pairing.scalar g
  let w := base g (← Pairing.scalar g)
  return (⟨twist g a,twist g b,g.pair w g.gen2⟩,⟨base g a,base g b,w⟩)

noncomputable def extract (g : Group) (msk : MSK) (id : ℕ) : PMF (BasePoint × BasePoint) := do
  let t ← Pairing.scalar g
  let u := g.curve.add (g.curve.smul id msk.u) msk.v
  return (g.curve.add msk.w (g.curve.smul t u),base g t)

noncomputable def derive (g : Group) (C : Components) (x y : TwistPoint) (z : Ext) :=
  KDF.eval C.kp C.kdf (encodeTuple [g.encTwist x,g.encTwist y]) (g.encGT z)

noncomputable def encrypt (g : Group) (C : Components) (mpk : MPK) (id : ℕ) (m : Word) :
    PMF Ciphertext := do
  let t ← Pairing.scalar g
  let x := twist g t
  let y := g.smul2 t (g.add2 (g.smul2 id mpk.u) mpk.v)
  let k ← derive g C x y (g.pow mpk.w t)
  return ⟨x,y,← Cipher.enc C.cp C.cipher k m⟩

noncomputable def decrypt (g : Group) (C : Components) (sk : BasePoint × BasePoint)
    (c : Ciphertext) : PMF Word := do
  let z := g.mul (g.pair sk.1 c.x) (g.pow (g.pair sk.2 c.y) (g.q-1))
  let k ← derive g C c.x c.y z
  Cipher.dec C.cp C.cipher k c.body
end Selective
end Foundations.BonehBoyen
