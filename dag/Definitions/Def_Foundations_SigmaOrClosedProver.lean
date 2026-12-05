import Definitions.Def_Foundations_SigmaOrClosedPublicCost
import Definitions.Def_Foundations_SigmaOrClosedChoice

/-! The OR prover accepts the native Sigma ABI on both witness branches.
The saved state retains the simulated challenge and the two local outputs. -/
set_option maxRecDepth 8192
namespace Foundations.SigmaOrClosedProver
open SigabaNeo SigabaNeo.Tape.Prog Cslib SigmaShares SigmaAndABI SigmaAndClosed
open ShamirRoot RSAHashWires RSAHashStages GQTape SigmaProtocol
abbrev Word := List Bool

def real (left : Bool) (A B : Interface) := if left then A else B
def wit (left : Bool) (x : Word) := left::x
def wt (left : Bool) (A B : Interface) := (real left A B).witness+1
def x := Expr.drop 1 (.reg 1)
def y (left : Bool) (A B : Interface) :=
  if left then firstField 2 A.statement else secondField 2 A.statement B.statement
def cSizes (left : Bool) (A B : Interface) (p : ℕ) := [p,wt left A B,limbs2 A.statement B.statement]
def args1 (honest side : Bool) (A B : Interface) :=
  if honest then tuple [.literal (real side A B).header,x,y side A B]
  else tuple [.literal (real side A B).header,y side A B]
def localLen (honest : Bool) (a : Interface) :=
  if honest then bytes [a.header.length,a.witness,a.statement] else bytes [a.header.length,a.statement]
def alg (honest : Bool) : Alg := if honest then Alg.commit else Alg.simulate
def stateLen (honest : Bool) (A : Interface) := if honest then A.state else A.response
noncomputable def first (left : Bool) (A B : Interface) (p h : ℕ) :=
  seq (route (cSizes left A B p) (tuple [args1 left true A B,args1 (!left) false A B]))
    (SigmaOrHonest.commit left (localLen left A) (localLen (!left) B) h A.commit B.commit (stateLen left A) (stateLen (!left) B)
      (A.impl.machine (alg left)) (B.impl.machine (alg (!left))))
noncomputable def commit (A B : Interface) (p h : ℕ) := SigmaOrClosedChoice.choose (2*p+2)
  (bytes (cSizes true A B p)) (bytes (cSizes false A B p)) (first true A B p h).M (first false A B p h).M

def privateWidth (left : Bool) (A B : Interface) (h : ℕ) := 2*h+2*stateLen left A+2*stateLen (!left) B+3
def rSizes (left : Bool) (A B : Interface) (p h : ℕ) :=
  cSizes left A B p ++ [privateWidth left A B h,h]
def frame3 (h a b : ℕ) := 2*h+2*a+2*b+3
def responsePacket (side : Bool) (A B : Interface) (s : Expr) := tuple [.literal (real side A B).header,x,y side A B,s]
def rArgs (left : Bool) (A B : Interface) (h : ℕ) :=
  let z := SigmaOrClosedPublic.parts 3 h (stateLen left A) (stateLen (!left) B)
  tuple [z.1,if left then responsePacket true A B z.2.1 else z.2.1,
    if left then z.2.2 else responsePacket false A B z.2.2,.reg 4]
def rLen (honest : Bool) (a : Interface) :=
  if honest then bytes [a.header.length,a.witness,a.statement,a.state] else a.response
noncomputable def realResponse (a : Interface) := seq (SigmaParallel.stage (a.impl.machine Alg.respond)) (route [a.response] (.reg 0))
noncomputable def second (left : Bool) (A B : Interface) (p h : ℕ) :=
  let a := real left A B
  seq (route (rSizes left A B p h) (rArgs left A B h))
    (seq (SigmaOrResponse.respond left h (rLen left A) (rLen (!left) B) a.response (realResponse a).M)
      (routeN (frame3 h A.response B.response) [] (tuple [.input])))
noncomputable def respond (A B : Interface) (p h : ℕ) := SigmaOrClosedChoice.choose (2*p+2)
  (bytes (rSizes true A B p h)) (bytes (rSizes false A B p h)) (second true A B p h).M (second false A B p h).M

def simInput (A B : Interface) :=
  tuple [tuple [.literal A.header,firstField 1 A.statement],
         tuple [.literal B.header,secondField 1 A.statement B.statement],.reg 2]
noncomputable def simulator (A B : Interface) (p h : ℕ) :=
  seq (route [p,limbs2 A.statement B.statement,h] (simInput A B))
    (SigmaORView.simulator (localLen false A) (localLen false B) h A.commit B.commit A.response B.response
      (A.impl.machine Alg.simulate) (B.impl.machine Alg.simulate))

theorem real_run (a : Interface) (u : Word) (μ : PMF Word) (raw : (a.impl.machine Alg.respond).run u=μ.map one)
    (width : ∀ w∈μ.support,w.length=a.response) : (realResponse a).M.run u=μ := by
  rw [realResponse,ShamirRoot.seq,Machine.run_andThenLin]
  change ((a.impl.machine Alg.respond).run u).bind _=μ
  rw [raw,PMF.bind_map]
  conv_rhs => rw [←PMF.bind_pure μ]
  apply RSATDF.MachAssembly.bind_congr_support
  intro w hw
  simpa [one,eval] using route_run [a.response] (.reg 0) [w] (by simp [width w hw])

end Foundations.SigmaOrClosedProver
