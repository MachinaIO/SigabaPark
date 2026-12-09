import Definitions.Def_Foundations_ROM
import Definitions.Def_Foundations_Signature

/-! # Signatures in the shared random-oracle model
Boneh–Shoup, Attack Games 13.1 and 13.2 in the ideal model of §8.10. The hash state passes
from key generation through all signing and public hash queries to verification. The ordinary,
strong, and query-limited variants use the respective plain game's forgery conditions. -/
namespace Foundations.ROMSignature
open SigabaNeo ROM
abbrev Implementation := ROM.Impl Signature.sig
variable (h : ROM.Params) (p : Signature.Params) (i : Implementation)

noncomputable def keyGen : Game (Word × Word) := do
  let keys ← i.run h Signature.Alg.keyGen (Signature.paramsWord p) []
  return (keys.getD 0 [],keys.getD 1 [])

noncomputable def sign (sk m : Word) := i.out1 h Signature.Alg.sign (Signature.paramsWord p) [sk,m]
noncomputable def verify (pk m sig : Word) := i.out1 h Signature.Alg.verify (Signature.paramsWord p) [pk,m,sig]

def Correct : Prop :=
  ∀ m, Signature.IsMsg p m → ∀ keys ∈ (keyGen h p i empty).support,
    ∀ s ∈ (sign h p i keys.1.2 m keys.2).support,
      ∀ r ∈ (verify h p i keys.1.1 m s.1 s.2).support, r.1 = [true]

noncomputable def forgeExp (lim : Option ℕ) (A : Machine 2) : PMF Signature.Outcome :=
  (keyGen h p i empty).bind fun keys => do
    let r ← runAdversary h A (ops := 1) (σ := Table) (fun q s =>
      if Signature.IsMsg p q.2 ∧ lim.all (fun n => decide (s.1.length < n)) then
        (sign h p i keys.1.2 q.2 s.2).map fun t => (t.1,s.1 ++ [(q.2,t.1)],t.2)
      else PMF.pure ([],s)) (encodeTuple [Signature.paramsWord p,keys.1.1]) ([],keys.2)
    match decodeArgs 2 r.1 with
    | some [m,sg] => return (some (m,sg),r.2.1,(← verify h p i keys.1.1 m sg r.2.2).1)
    | _ => return (none,r.2.1,[])

def SecureWith (lim : Option ℕ) (strong : Bool) : Prop :=
  ∀ A : Machine 2, WinBits p.secBits A.cost (prob (forgeExp h p i lim A)
    (if strong then Signature.StronglyWins p else Signature.Wins p))
def Secure := SecureWith h p i none false
def StronglySecure := SecureWith h p i none true
def QTimeSecure (q : ℕ) := SecureWith h p i (some q) false
def StronglyQTimeSecure (q : ℕ) := SecureWith h p i (some q) true
def cost := i.cost [Signature.Alg.keyGen,Signature.Alg.sign,Signature.Alg.verify]

end Foundations.ROMSignature
