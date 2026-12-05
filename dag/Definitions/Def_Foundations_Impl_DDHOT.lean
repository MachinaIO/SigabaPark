import Definitions.Def_Foundations_OT
import Definitions.Def_Foundations_DLog_Group

/-!
# Multiplicative ElGamal oblivious transfer of a bit

Boneh–Shoup v0.6, Figure 23.17, pp. 1056–1057. The two possible messages are
encoded by the identity and the generator of the prime-order subgroup. Group
elements in the laws are specified by their exponents; only the encoded group
elements, never their exponents, are given to the machines. Each exponent is
sampled by reducing a separate block of t fair bits modulo q. The four laws
specify the machines on well-formed inputs. Correctness holds for every coin
string of the prescribed length, independently of the sampling bias.
-/

namespace Foundations.DDHOT
open SigabaNeo
open DLog

def params (secBits t : ℕ) : OT.Params := ⟨secBits, 1, 2*t, t⟩

def scalar (P : ZpParams) (w : List Bool) : ZMod P.q :=
  w.foldr (fun b a => a + a + if b then 1 else 0) 0

def elt (P : ZpParams) (x : ZMod P.q) : List Bool := P.elt x.val

def pair (P : ZpParams) (σ : Bool) (δ α : ZMod P.q) : ZMod P.q × ZMod P.q :=
  if σ then (δ - α, α) else (α, δ - α)

def request (P : ZpParams) (u : ZMod P.q × ZMod P.q) : List Bool :=
  encodeTuple [elt P u.1, elt P u.2]

def response (P : ZpParams) (β c₀ c₁ : ZMod P.q) : List Bool :=
  encodeTuple [elt P β, elt P c₀, elt P c₁]

def mask (P : ZpParams) (u β : ZMod P.q) (b : Bool) : ZMod P.q :=
  u * β + if b then 1 else 0

structure Laws (P : ZpParams) (secBits t : ℕ) (I : Impl OT.sig) : Prop where
  s1 : ∀ (i j : Bool) s, s.length = 2*t →
    out1 I OT.Alg.s1 (OT.paramsWord (params secBits t)) [[i], [j], s] =
      PMF.pure (elt P (scalar P (s.take t)))
  r1 : ∀ (σ : Bool) r δ, r.length = t →
    out1 I OT.Alg.r1 (OT.paramsWord (params secBits t)) [encBit σ, r, elt P δ] =
      PMF.pure (request P (pair P σ δ (scalar P r)))
  s2 : ∀ (i j : Bool) s u, s.length = 2*t →
    out1 I OT.Alg.s2 (OT.paramsWord (params secBits t)) [[i], [j], s, request P u] =
      let β := scalar P (s.drop t)
      PMF.pure (response P β (mask P u.1 β i) (mask P u.2 β j))
  r2 : ∀ (σ : Bool) r δ β c₀ c₁, r.length = t →
    out1 I OT.Alg.r2 (OT.paramsWord (params secBits t))
        [encBit σ, r, elt P δ, response P β c₀ c₁] =
      PMF.pure [decide ((if σ then c₁ else c₀) ≠ scalar P r * β)]

end Foundations.DDHOT
