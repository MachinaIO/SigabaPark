import Definitions.Def_Foundations_FSLocalSession
import Definitions.Def_Foundations_FSMarkedTape
import Definitions.Def_Foundations_FSFinalPort
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! # Uniform aggregate tape budget for the one-session reduction
The sum charges the slot sampler, native checkpoint tape, final verifier port,
a full allowance of local cache calls, one programmed challenge, and the final
response gate. Constants are independent of the adversary and ROM parameters.
The accounting is for these machines and their invocations. -/
namespace Foundations.FSReductionBudget
open SigabaNeo ROM MerkleBounds

structure Args where
  h : ROM.Params
  A : Machine 1
  j : ℕ
  allowed : j<2^Nat.clog 2 (A.time+1)

def width (a : Args) := a.h.maxInput+a.h.outLen+a.A.cost
def calls (a : Args) := a.A.time+1
def digits (a : Args) := Nat.clog 2 (calls a)

noncomputable def work (a : Args) :=
  (FSIndexTape.machine (digits a)).cost+(FSMarkedTape.machine a.j a.A).cost+
  (FSFinalPort.machine a.h a.A).cost+
  calls a*(FSCacheTape.machine (calls a) (FSPrefixSpace.room a.h (calls a)) a.h.outLen).cost+
  (FSCacheTape.given a.j (FSPrefixSpace.room a.h a.j)).cost+
  (FSSessionReplyTape.machine (FSSessionBounds.room a.h a.A)).cost

private abbrev P (f : Args → ℕ) := Poly width f
private abbrev c (n : ℕ) : P (fun _ => n) := MerkleBounds.const n

theorem uniform : ∃ K d : ℕ, ∀ a : Args, work a≤K*(width a+1)^d := by
  have M : P (fun a => a.h.maxInput) := linear (by intro a; unfold width; omega)
  have L : P (fun a => a.h.outLen) := linear (by intro a; unfold width;omega)
  have A : P (fun a => a.A.cost) := linear (by intro a; unfold width;omega)
  have T : P (fun a => a.A.time) := A.of_le (fun a => by unfold Machine.cost;omega)
  have Q : P calls := T.add (c 1)
  have J : P (fun a => a.j) := ((c 2).mul Q).of_le
    (fun a => a.allowed.le.trans (FSIndexTape.coverage a.A.time).2)
  have D : P digits := Q.of_le (fun a => Nat.clog_le_of_le_pow ((@Nat.lt_two_pow_self (calls a)).le))
  have ix := ((c GGMHM.KM).mul ((((c 3).mul D).add (c 4)).pow 2))
  have ixc : P (fun a => (FSIndexTape.machine (digits a)).cost) := ix.of_le (fun a => FSIndexTape.cost _)
  have ck : P (fun a => (FSMarkedTape.machine a.j a.A).cost) := (((c 100).mul ((J.add (c 2)).pow 2)).mul A).of_le (fun a => FSMarkedTape.cost a.j a.A)
  have R : P (fun a => FSSessionBounds.room a.h a.A) := ((M.add L).add T).add (c 1)
  have port := ((((c 8).mul R).add (c 4)).add (c 29)).mul (((c 2).mul ((T.add (c 2)).pow 2)).mul A)
  have portc : P (fun a => (FSFinalPort.machine a.h a.A).cost) := port.of_le (fun a => FSFinalPort.cost ..)
  have E : P (fun a => FSPrefixSpace.perEntry a.h) := ((c 4).mul (M.add L)).add (c 11)
  have room {N : Args → ℕ} (hn : P N) : P (fun a => FSPrefixSpace.room a.h (N a)) := (M.add L).add (hn.mul E)
  have size {N : Args → ℕ} (hn : P N) : P (fun a => FSCacheTape.bound (N a)+1) :=
    ((c 32).mul (hn.add (c 1))).add (c 1)
  have ca := (c GGMHM.KM).mul (((((c 400).mul (Q.add (c 1))).mul (size (room Q))).add ((c 3).mul L)).pow 2)
  have cc : P (fun a => (FSCacheTape.machine (calls a) (FSPrefixSpace.room a.h (calls a)) a.h.outLen).cost) :=
    ca.of_le (fun a => FSCacheTape.cost ..)
  have ins := (c GGMHM.KM).mul ((((c 500).mul (J.add (c 1))).mul (size (room J))).pow 2)
  have ic : P (fun a => (FSCacheTape.given a.j (FSPrefixSpace.room a.h a.j)).cost) := ins.of_le (fun a => FSCacheTape.given_cost ..)
  have rr := (c GGMHM.KM).mul (((c 100).mul (size R)).pow 2)
  have ec : P (fun a => (FSSessionReplyTape.machine (FSSessionBounds.room a.h a.A)).cost) := rr.of_le (fun a => FSSessionReplyTape.cost ..)
  exact ((((ixc.add ck).add portc).add (Q.mul cc)).add ic).add ec
end Foundations.FSReductionBudget
