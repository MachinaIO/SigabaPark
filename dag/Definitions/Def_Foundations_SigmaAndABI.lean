import Definitions.Def_Foundations_SigmaAndHonest
import Definitions.Def_Foundations_Sigma

/-! # Five-algorithm AND packaging for the Sigma protocol ABI
Each local machine receives its own parameter header and fields in its
original order. Witnesses, statements, commitments, states and responses
are pairs of encoded branch values. Challenges are shared verbatim. -/
namespace Foundations.SigmaAndABI
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GQTape
open ShamirRoot RSAHashWires RSAHashStages SigmaShares
abbrev W := List Bool
inductive Field where
  | shared (n : ℕ)
  | paired (l r : ℕ)
def Field.size : Field → ℕ
  | .shared n => n
  | .paired l r => limbs2 l r
def Field.part (left : Bool) : Field → ℕ
  | .shared n => n
  | .paired l r => if left then l else r
def Field.read (left : Bool) (i : ℕ) : Field → Expr
  | .shared _ => .reg i
  | .paired l r => if left then firstField i l else secondField i l r

structure Interface where
  header : W
  witness : ℕ
  statement : ℕ
  commit : ℕ
  state : ℕ
  response : ℕ
  impl : Impl SigmaProtocol.sig

def spec (A B : Interface) (h : ℕ) (alg : SigmaProtocol.Alg) : List Field :=
  let x := Field.paired A.witness B.witness
  let y := Field.paired A.statement B.statement
  let t := Field.paired A.commit B.commit
  let s := Field.paired A.state B.state
  let z := Field.paired A.response B.response
  let c := Field.shared h
  ![[x,y],[x,y,s,c],[y,t,c,z],[y,t,c,z,c,z],[y,c]] alg

def params (header : W) (left : Bool) (fs : List Field) := tuple
  (.literal header :: fs.zipIdx.map (fun fi => fi.1.read left (fi.2+1)))
def both (A B : Interface) (fs : List Field) := tuple [params A.header true fs,params B.header false fs]
def inputLen (header : W) (left : Bool) (fs : List Field) := bytes (header.length::fs.map (Field.part left))
def wrap (a b : ℕ) := tuple [tuple [.payload a (.reg 0),.payload b (.reg 1)]]

noncomputable def finish (A B : Interface) (h : ℕ) (alg : SigmaProtocol.Alg) :=
  let fs := spec A B h alg
  let l := inputLen A.header true fs
  let r := inputLen B.header false fs
  let M := A.impl.machine alg
  let N := B.impl.machine alg
  let one := fun a b => seq (SigmaParallel.parallel l r (2*a+1) (2*b+1) M N)
    (route [2*a+1,2*b+1] (wrap a b))
  ![SigmaAndHonest.commit l r A.commit B.commit A.state B.state M N,
    one A.response B.response,
    seq (SigmaParallel.parallel l r 3 3 M N) verdict,
    one A.witness B.witness,
    SigmaAndHonest.commit l r A.commit B.commit A.response B.response M N] alg

noncomputable def call (A B : Interface) (p h : ℕ) (alg : SigmaProtocol.Alg) :=
  let fs := spec A B h alg
  seq (route (p::fs.map Field.size) (both A B fs)) (finish A B h alg)

theorem route_det (ks : List ℕ) (e : Expr) : (route ks e).M.Deterministic := by
  apply XProg.deterministic_toMachineB
  generalize wires (bytes ks) ks e = ws
  induction ws with
  | nil => rfl
  | cons b ws ih =>
    cases b with
    | inl b => exact Bool.and_eq_true_iff.mpr ⟨rfl,ih⟩
    | inr i => exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨NumberKit.coinFree_dropN ..,rfl⟩⟩,ih⟩

theorem seq_det (a b : Stage) (ha : a.M.Deterministic) (hb : b.M.Deterministic) : (seq a b).M.Deterministic :=
  Carry.deterministic_andThenLin _ _ ha hb
theorem save_det (ks : List ℕ) (e : Expr) (a : Stage) (ha : a.M.Deterministic) : (save ks e a).M.Deterministic :=
  seq_det _ _ (route_det _ _) (Carry.deterministic_onFirst _ ha _)
theorem par_det (l r s t : ℕ) (M N : Machine) (hm : M.Deterministic) (hn : N.Deterministic) :
    (SigmaParallel.parallel l r s t M N).M.Deterministic :=
  seq_det _ _ (save_det _ _ _ hm) (seq_det _ _ (save_det _ _ _ hn) (route_det _ _))
theorem verdict_det : verdict.M.Deterministic :=
  seq_det _ _ (route_det _ _) (GlueP.deterministic_boundedM _ (HashAuthTape.cmp_shape 14).2 _)

noncomputable def implementation (A B : Interface) (p h : ℕ) : Impl SigmaProtocol.sig where
  machine i := (call A B p h i).M
  deterministic i hi := by
    apply seq_det _ _ (route_det _ _)
    have m := A.impl.deterministic i hi
    have n := B.impl.deterministic i hi
    fin_cases i
    · contradiction
    · contradiction
    · exact seq_det _ _ (par_det _ _ _ _ _ _ m n) verdict_det
    · exact seq_det _ _ (par_det _ _ _ _ _ _ m n) (route_det _ _)
    · contradiction
end Foundations.SigmaAndABI
