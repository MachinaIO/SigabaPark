import Definitions.Def_Foundations_GQSigmaProtocol
import Definitions.Def_Foundations_PreimageSigmaProtocol
import Definitions.Def_Foundations_SigmaClosedGuard
/-! # A tape compiler for the group-homomorphism preimage Sigma protocol
Boneh–Shoup, Figure 19.9 and Theorem 19.12, pp. 780–781. The operations are
machines for sampling, applying the homomorphism, group arithmetic, membership
in the witness encoding, and computing a signed scalar from two challenges.
None of these operations consumes a transcript or a pair of responses. -/
namespace Foundations.HomSigmaTape
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open ShamirRoot RSAHashStages RSAHashWires SigmaParallel
abbrev W := List Bool
structure Kit where
  group : ℕ
  target : ℕ
  challenge : ℕ
  magnitude : ℕ
  identity : W
  sample : Machine
  hom : Machine
  actG : Machine
  actH : Machine
  divide : Machine
  scalar : Machine
  member : Machine
structure Encoding (G H : Type) where
  src : G ↪ W
  dst : H ↪ W
  desc : W
abbrev relation {G H : Type} [CommGroup G] [CommGroup H] (D : Encoding G H) (f : G →* H) : SigmaProtocol.Relation where
  X := G
  Y := H
  encX := D.src
  encY := D.dst
  rel x y := f x=y
  desc := D.desc

def coefficient (m a b : ℕ) : ℤ := if b≤a then m.gcdB (a-b) else -(m.gcdB (b-a))
def scalarWord (w : ℕ) (z : ℤ) := encodeTuple [[decide (z<0)],toBits w z.natAbs]
def value (a : W) := SigabaNeo.Lattices.Algo.val a
structure Laws {G H : Type} [CommGroup G] [CommGroup H] (D : Encoding G H) (f : G →* H)
    (K : Kit) (μ : PMF G) : Prop where
  srcLen : ∀ a,(D.src a).length=K.group
  dstLen : ∀ a,(D.dst a).length=K.target
  one : K.identity=D.src 1
  sample : K.sample.run []=μ.map D.src
  hom : ∀ x,K.hom.run (D.src x)=PMF.pure (D.dst (f x))
  actG : ∀ a b (neg : Bool) (bits : W), (bits.length=K.challenge ∨ bits.length=K.magnitude) → K.actG.run (encodeTuple [D.src a,D.src b,[neg],bits])=
    PMF.pure (D.src (a*(if neg then (b^(value bits))⁻¹ else b^(value bits))))
  actH : ∀ a b (neg : Bool) (bits : W), bits.length=K.challenge → K.actH.run (encodeTuple [D.dst a,D.dst b,[neg],bits])=
    PMF.pure (D.dst (a*(if neg then (b^(value bits))⁻¹ else b^(value bits))))
  divide : ∀ a b,K.divide.run (encodeTuple [D.src a,D.src b])=PMF.pure (D.src (a/b))
  scalar : ∀ c d : W,c.length=K.challenge → d.length=K.challenge → c≠d →
    let z := coefficient (Nat.card H) (value c) (value d)
    z.natAbs<2^K.magnitude ∧ K.scalar.run (encodeTuple [c,d])=PMF.pure (scalarWord K.magnitude z)
  member : ∀ a : W,a.length=K.group → ∀ b : Bool,(b=true ↔ ∃ x,D.src x=a) →
    K.member.run a=PMF.pure [b]

noncomputable def call (ks : List ℕ) (arg : Expr) (M : Machine) := seq (route ks arg) (stage M)
noncomputable def push (ks : List ℕ) (arg : Expr) (M : Machine) := save ks arg (stage M)
noncomputable def bindOp (ks : List ℕ) (arg : Expr) (M : Machine) (body : Stage) :=
  seq (push ks arg M) body
theorem call_law (ks : List ℕ) (arg : Expr) (M : Machine) (ws : List W) (hs : ws.map List.length=ks) :
    (call ks arg M).M.run (encodeTuple ws)=M.run (eval id (encodeTuple ws) ws arg) :=
  followed _ _ _ _ (route_run ks arg ws hs)
theorem bind_law (ks : List ℕ) (arg : Expr) (M : Machine) (body : Stage) (ws : List W) (hs : ws.map List.length=ks) :
    (bindOp ks arg M body).M.run (encodeTuple ws)=(M.run (eval id (encodeTuple ws) ws arg)).bind
      (fun z => body.M.run (encodeTuple (z::ws))) := by
  rw [bindOp,ShamirRoot.seq,Machine.run_andThenLin,push,GQTape.save_law _ _ _ ws hs,PMF.bind_map];rfl
def sizes (K : Kit) (P : ℕ) : SigmaProtocol.Alg → List ℕ :=
  ![[P,K.group,K.target],[P,K.group,K.target,K.group,K.challenge],[P,K.target,K.target,K.challenge,K.group],
    [P,K.target,K.target,K.challenge,K.group,K.challenge,K.group],[P,K.target,K.challenge]]
def output1 := tuple [.reg 0]
def outputPair (a b : ℕ) := tuple [.reg a,.reg b]
def act (a b c : ℕ) (neg : Bool) := tuple [.reg a,.reg b,.literal [neg],.reg c]
noncomputable def commit (K : Kit) (P : ℕ) := let ks := sizes K P 0
  bindOp ks (.literal []) K.sample (bindOp (K.group::ks) (.reg 0) K.hom
    (route (K.target::K.group::ks) (outputPair 0 1)))
noncomputable def respond (K : Kit) (P : ℕ) := let ks := sizes K P 1
  bindOp ks (act 3 1 4 false) K.actG (route (K.group::ks) output1)
noncomputable def simulate (K : Kit) (P : ℕ) := let ks := sizes K P 4
  bindOp ks (.literal []) K.sample (bindOp (K.group::ks) (.reg 0) K.hom
    (bindOp (K.target::K.group::ks) (act 0 3 4 true) K.actH
      (route (K.target::K.target::K.group::ks) (outputPair 0 2))))
noncomputable def decision (K : Kit) (P : ℕ) := let ks := sizes K P 2
  bindOp ks (.reg 4) K.hom (bindOp (K.target::ks) (act 0 2 4 true) K.actH
    (call (K.target::K.target::ks) (outputPair 0 4) (GQTape.compareWords K.target).M))
noncomputable def verify (K : Kit) (P : ℕ) := let ks := sizes K P 2
  SigmaClosedGuard.machine (GQIDVerifier.layout ks)
    (SigmaGate.gated ks (.reg 4) (stage K.member) (decision K P) (encodeTuple [[false]])).M
def extArg (K : Kit) := tuple [.literal K.identity,.reg 1,SigmaShares.firstField 0 1,SigmaShares.secondField 0 1 K.magnitude]
noncomputable def extract (K : Kit) (P : ℕ) := let ks := sizes K P 3
  bindOp ks (outputPair 4 6) K.divide (bindOp (K.group::ks) (outputPair 4 6) K.scalar
    (bindOp (SigmaShares.limbs2 1 K.magnitude::K.group::ks) (extArg K) K.actG
      (route (K.group::SigmaShares.limbs2 1 K.magnitude::K.group::ks) output1)))
noncomputable def implementation (K : Kit) (P : ℕ) : Impl SigmaProtocol.sig where
  machine i := ![(commit K P).M,(respond K P).M,GQIDAlgorithms.fixed (verify K P),
    GQIDAlgorithms.fixed (extract K P).M,(simulate K P).M] i
  deterministic i h := by
    fin_cases i
    · contradiction
    · contradiction
    · exact GQIDAlgorithms.fixed_det _
    · exact GQIDAlgorithms.fixed_det _
    · contradiction
end Foundations.HomSigmaTape
