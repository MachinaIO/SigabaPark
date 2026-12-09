import Definitions.Def_Foundations_ROM
import Definitions.Def_Foundations_PRF

/-! # Random-oracle PRF game (Boneh–Shoup §8.10.2, Attack Game 8.4)
The challenge accepts words up to the message bound, as in Theorem 8.9. The ideal PRF table
is independent of the shared hash table. Repeated challenge queries are permitted. The
implementation evaluates the real PRF with one explicit hash channel and pays its machine cost.
The security statement refers to an ideal random oracle. -/
namespace Foundations.ROMPRF
open SigabaNeo ROM
abbrev Implementation := ROM.Impl PRF.sig

noncomputable def challenge (h : ROM.Params) (p : PRF.Params) (i : Implementation)
    (ideal : Bool) (k : Word) (q : Fin 1 × Word) : StateT (Table × ROM.State) PMF Word :=
  fun s => if q.2.length ≤ p.inLen then
    if ideal then (Cslib.memoize (fun _ => uniformWord p.outLen) q.2 s.1).map
      fun r => (r.1,r.2,s.2)
    else liftGame (i.out1 h PRF.Alg.eval (PRF.paramsWord p) [k,q.2]) s
  else PMF.pure ([],s)

noncomputable def experiment (h : ROM.Params) (p : PRF.Params) (i : Implementation)
    (ideal : Bool) (A : Machine 2) : PMF (Word × (Table × ROM.State)) :=
  (uniformWord p.keyLen).bind fun k =>
    runAdversary h A (challenge h p i ideal k) (PRF.paramsWord p) ([],empty)

def WellFormed (h : ROM.Params) (p : PRF.Params) (i : Implementation) : Prop :=
  ∀ k x : Word, k.length = p.keyLen → x.length ≤ p.inLen →
    ∀ r ∈ (i.out1 h PRF.Alg.eval (PRF.paramsWord p) [k,x] empty).support, r.1.length = p.outLen

def Secure (h : ROM.Params) (p : PRF.Params) (i : Implementation) : Prop :=
  ∀ A : Machine 2, IndistBits p.secBits A.cost (outputsOne (experiment h p i false A))
    (outputsOne (experiment h p i true A))

def cost (i : Implementation) := i.cost [PRF.Alg.eval]
end Foundations.ROMPRF
