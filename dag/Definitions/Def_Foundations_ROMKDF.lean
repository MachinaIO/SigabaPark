import Definitions.Def_Foundations_ROM

/-! # Random-oracle key derivation from an unpredictable secret
Boneh–Shoup §8.10.2, Theorem 8.10, p. 331. The source is a joint law of the hidden secret
and its public leakage, allowing randomized leakage. The challenger invokes the derivation
machine in the real experiment; the ideal challenge is uniform and independent. The adversary
can query the same idealized hash in either experiment. A list guesser receives only leakage.
-/
namespace Foundations.ROMKDF
open SigabaNeo ROM

abbrev Source := PMF (Word × Word)
def sig (_ : Fin 1) : AlgSig := ⟨"derive",["secret"],["key"],false⟩
abbrev Implementation := ROM.Impl sig

def ValidSource (h : ROM.Params) (d : Source) : Prop :=
  ∀ r ∈ d.support, r.1.length ≤ h.maxInput

def paramsWord (h : ROM.Params) := encodeTuple [unary h.maxInput,unary h.outLen]

noncomputable def experiment (h : ROM.Params) (i : Implementation) (d : Source)
    (ideal : Bool) (A : Machine 1) : PMF (Word × ROM.State) :=
  d.bind fun r =>
    (if ideal then (uniformWord h.outLen).map (fun y => (y,empty))
     else i.out1 h 0 (paramsWord h) [r.1] empty).bind fun z =>
      A.runWith (fun q => ROM.hash h true q.2) (encodeTuple [paramsWord h,r.2,z.1]) z.2

def Secure (secBits : ℕ) (h : ROM.Params) (i : Implementation) (d : Source) : Prop :=
  ∀ A : Machine 1, IndistBits secBits A.cost (outputsOne (experiment h i d false A))
    (outputsOne (experiment h i d true A))

noncomputable def listGuess (h : ROM.Params) (d : Source) (budget : ℕ) (B : Machine) : ℝ :=
  prob (d.bind fun r => (B.run (encodeTuple [paramsWord h,r.2])).map fun w => (r.1,w))
    fun r => ∃ guesses : List Word, guesses.length ≤ budget ∧ encodeTuple guesses = r.2 ∧ r.1 ∈ guesses

def cost (i : Implementation) := i.cost [0]
end Foundations.ROMKDF
