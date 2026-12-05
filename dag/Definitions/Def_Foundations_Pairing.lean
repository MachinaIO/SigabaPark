import Definitions.Def_Foundations_Pairing_Estimate
import Definitions.Def_Foundations_DLog

/-!
# Pairing assumptions as word-valued challenger games

Boneh–Shoup v0.6, Chapter 15, Games 15.1 (p. 628), 15.4 (p. 640) and 15.8 (pp. 649–650).
Here g1 denotes the book's g₀ and g2 denotes its g₁. Parameters and
generators are fixed and public. Components are concatenated at their
fixed widths. Search gain is success probability. Decision gain is
squared distinguishing advantage. The computational BDH game uses the
same tuple as Game 15.8. We also give an asymmetric fixed-generator
strong-DH variant with the power sequence in G1 and an α multiple in G2.
The parameter d counts the powers and q is the group order.
-/

namespace Foundations.Pairing

open SigabaNeo

abbrev SearchLaw := PMF (List Bool × Set (List Bool))

noncomputable def scalar (P : Params) := P.curve.desc.expLaw

noncomputable def coCDHLaw (P : Params) : SearchLaw := do
  let a ← scalar P
  let b ← scalar P
  return (P.g1 a ++ P.g2 a ++ P.g1 b, {P.g1 (a*b%P.q)})

def bdhInput (P : Params) (a b c : ℕ) :=
  P.g1 a ++ P.g2 a ++ P.g1 b ++ P.g2 c

noncomputable def bdhSample (P : Params) : PMF (List Bool × List Bool) := do
  let a ← scalar P
  let b ← scalar P
  let c ← scalar P
  return (bdhInput P a b c, P.gt (a*b*c%P.q))

noncomputable def dbdhIdeal (P : Params) : PMF (List Bool) := do
  let a ← scalar P
  let b ← scalar P
  let c ← scalar P
  let r ← scalar P
  return bdhInput P a b c ++ P.gt r

/-- Powers are reduced modulo q at each exponentiation. -/
def powers (P : Params) (a d : ℕ) :=
  (List.range d).flatMap fun i => P.g1 (DLog.powMod a (i+1) P.q)

noncomputable def dCDHLaw (P : Params) (d : ℕ) : SearchLaw := do
  let a ← scalar P
  let h ← scalar P
  let input := powers P a d ++ P.g2 a ++ P.g2 h ++ P.g2 (h * DLog.powMod a (d+2) P.q % P.q)
  return (input, {P.gt (h * DLog.powMod a (d+1) P.q % P.q)})

/-- Fixed-generator type-3 strong-DH variant. The solver chooses c,
with a+c nonzero, and encodes c followed by [1/(a+c)]G1. -/
noncomputable def sdhLaw (P : Params) (d : ℕ) : SearchLaw :=
  (scalar P).map fun a =>
    (powers P a d ++ P.g2 a, {w | ∃ c < P.q, (a+c)%P.q ≠ 0 ∧
      w = P.curve.desc.encScalar c ++ P.g1 (DLog.powMod (a+c) (P.q-2) P.q)})

noncomputable def coCDH : Assumption where
  Params := Params
  problem P := .search (coCDHLaw P)
  H := Estimate.H

noncomputable def cdhG1 : Assumption where
  Params := Params
  problem P := .search P.curve.desc.cdhLaw
  H := Estimate.H

noncomputable def bdh : Assumption where
  Params := Params
  problem P := .search ((bdhSample P).map fun (w,z) => (w,{z}))
  H := Estimate.H

noncomputable def dbdh : Assumption where
  Params := Params
  problem P := .decision ((bdhSample P).map fun (w,z) => w ++ z) (dbdhIdeal P)
  H := Estimate.H

noncomputable def dCDH : Assumption where
  Params := Estimate.PowerParams
  problem X := .search (dCDHLaw X.grp X.d)
  H X := Estimate.powerH X true

noncomputable def qSDH : Assumption where
  Params := Estimate.PowerParams
  problem X := .search (sdhLaw X.grp X.d)
  H X := Estimate.powerH X false

end Foundations.Pairing
