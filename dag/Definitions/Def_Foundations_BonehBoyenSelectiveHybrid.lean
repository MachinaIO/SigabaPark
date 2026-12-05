import Definitions.Def_Foundations_BonehBoyenAlgorithms
import Definitions.Def_Foundations_BLSGroupROM

/-!
# Punctured-key hybrid for selective Boneh–Boyen IBE

Boneh–Shoup Theorem 15.7. The public shift δ makes the master exponent
αβ+δ exactly uniform, even at α=0. The offset κ determines the second
public exponent after the target is selected. Subsequent key responses
use an independently translated key randomizer. The challenge uses the
real DBDH target plus the public correction δρ. Scalars on these tapes
describe group elements in the distributional experiment.
-/
namespace Foundations.BonehBoyen.SelectiveHybrid
open SigabaNeo Cslib
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

structure Encoding (F : Type) where
  identity : Word → Option F
  vk : F → F → F → Word
  key : F × F → Word
  encryptBody : F → F → F → Word → PMF Word

/-- Concrete generation of the ciphertext body from the two source
exponents and the target exponent, using the scheme's KDF and cipher. -/
noncomputable def pairingEncoding (g : Group) [NeZero g.q] (C : Selective.Components)
    (decode : Word → Option (ZMod g.q)) : Encoding (ZMod g.q) where
  identity := decode
  vk a v w := encodeTuple [g.g2 a.val,g.g2 v.val,g.gt w.val]
  key k := encodeTuple [g.g1 k.1.val,g.g1 k.2.val]
  encryptBody x y z m := do
    let k ← KDF.eval C.kp C.kdf (encodeTuple [g.g2 x.val,g.g2 y.val]) (g.gt z.val)
    let c ← Cipher.enc C.cp C.cipher k m
    return encodeTuple [g.g2 x.val,g.g2 y.val,c]

abbrev State (F : Type) := Option (F × F × F × Bool)

/-- Convert the simulator registers into the honest master registers. -/
def project (a b : F) : State F → State F :=
  Option.map fun (target,κ,δ,used) => (target,κ-a*target,δ+a*b,used)

def keyAnswer (sim : Bool) (a b target v w j t : F) : F × F :=
  if sim then
    let k := puncturedKey a b v target j t
    (w+k.1,k.2)
  else ibeKey a v w j t

theorem key_law (a b target κ δ j : F) (hj : j≠target) :
    (Probability.PMF.uniformOfFintype F).map (keyAnswer true a b target κ δ j) =
    (Probability.PMF.uniformOfFintype F).map (keyAnswer false a b target (κ-a*target) (δ+a*b) j) := by
  let e := Equiv.subRight (b/(j-target))
  have hs := Probability.PMF.uniformOfFintype_map_equiv e
  conv_rhs => rw [←hs,PMF.map_comp]
  congr 1
  funext t
  apply Prod.ext
  · change δ+(-(b*κ)/(j-target)+(a*(j-target)+κ)*t) =
      (δ+a*b)+(a*j+(κ-a*target))*(t-b/(j-target))
    field_simp [sub_ne_zero.mpr hj];ring
  · rfl

noncomputable def handler (E : Encoding F) (p : IBE.Params) (sim bit : Bool)
    (a b ρ : F) (q : Fin 3 × Word) (s : State F) : PMF (Word × State F) :=
  match s with
  | none =>
    if q.1=IBE.selSelectOp ∧ IBE.IsId p q.2 then
      match E.identity q.2 with
      | none => PMF.pure ([],none)
      | some target =>
        (Probability.PMF.uniformOfFintype (F×F)).map fun (v,w) =>
          (if sim then E.vk a (v-a*target) (w+a*b) else E.vk a v w,
            some (target,v,w,false))
    else PMF.pure ([],none)
  | some (target,v,w,used) =>
    if q.1=IBE.selKeyOp then
      match E.identity q.2 with
      | some j =>
        if IBE.IsId p q.2 ∧ j≠target then
          ((Probability.PMF.uniformOfFintype F).map (keyAnswer sim a b target v w j)).map
            fun k => (E.key k,s)
        else PMF.pure ([],s)
      | none => PMF.pure ([],s)
    else if q.1=IBE.selEncOp then
      match decodeArgs 2 q.2 with
      | some [m,n] =>
        if !used ∧ IBE.IsMsg p m ∧ IBE.IsMsg p n ∧ m.length=n.length then
          let y := if sim then v*ρ else (a*target+v)*ρ
          let z := if sim then a*b*ρ+w*ρ else w*ρ
          (E.encryptBody ρ y z (if bit then n else m)).map fun c => (c,some (target,v,w,true))
        else PMF.pure ([],s)
      | _ => PMF.pure ([],s)
    else PMF.pure ([],s)

theorem project_step (E : Encoding F) (p : IBE.Params) (bit : Bool) (a b ρ : F)
    (q : Fin 3 × Word) (s : State F) :
    (handler E p true bit a b ρ q s).map (Prod.map id (project a b)) =
      handler E p false bit a b ρ q (project a b s) := by
  cases s with
  | none =>
    by_cases cond : q.1=IBE.selSelectOp ∧ IBE.IsId p q.2
    · simp only [handler,project,Option.map_none,ite_eq_left cond]
      cases h : E.identity q.2 with
      | none => exact PMF.pure_map ..
      | some t =>
        dsimp only
        let e : F×F ≃ F×F := (Equiv.subRight (a*t)).prodCongr (Equiv.addRight (a*b))
        have he := Probability.PMF.uniformOfFintype_map_equiv e
        conv_rhs => rw [←he,PMF.map_comp]
        rw [PMF.map_comp]
        rfl
    · simp [handler,project,cond]
  | some s =>
    rcases s with ⟨t,v,w,u⟩
    simp only [handler,project,Option.map_some]
    split
    · split
      · rename_i j hj
        by_cases legal : IBE.IsId p q.2 ∧ j≠t
        · simp only [ite_eq_left legal,key_law a b t v w j legal.2,PMF.map_comp];rfl
        · simp [legal,project]
      · simp [project]
    · split
      · split <;> try simp [project]
        split <;> simp [project,PMF.map_comp,Function.comp_def,add_mul,add_comm]
      · simp [project]

theorem adaptive (E : Encoding F) (p : IBE.Params) (bit : Bool) (a b ρ : F)
    (A : Machine 3) :
    (A.runWith (handler E p true bit a b ρ) (IBE.paramsWord p) none).map
      (Prod.map id (project a b)) = A.runWith (handler E p false bit a b ρ) (IBE.paramsWord p) none :=
  ProbOracleComp.runWith_map_state _ _ (project a b) (project_step E p bit a b ρ)
    (A.machine.runOracle A.time _) none

end Foundations.BonehBoyen.SelectiveHybrid
