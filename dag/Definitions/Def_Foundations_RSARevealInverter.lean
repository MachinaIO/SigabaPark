import Definitions.Def_Foundations_RSARevealSamplePost
import Definitions.Def_Foundations_RSARevealSelectedRecovery
import Definitions.Def_Foundations_Impl_GGM_Extract

/-! # Native interactive RSA inverter with timeout, protected table and extraction
The physical sampler retains the original challenge and all hidden blinders across
the client run. Its final tape carries the claimed slot and candidate, followed
by the private rows, into the marked-slot and arithmetic recovery machines. -/
namespace Foundations.RSARevealInverter
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing RSAHashStages RSAHashWires
open RSARevealSampledDriver (prep supportCalls valid accepted)
abbrev W := List Bool

open RSARevealSamplePost (sample sampling)
def dupExpr : Expr := .cat (.framed .input) .input
noncomputable def client (A : Machine 1) (w e : ℕ) (ms : List Bool) :=
  let M:=RSARevealAccepted.machine A w e ms
  M.andThenLin (GGMExt.extM M.time)
noncomputable def post (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (ms : List Bool) :=
  let w:=2*rp.primeBits
  let N:=RSARevealTimeoutDriver.size w ms.length
  (routeN N [] dupExpr).M.andThenLin ((Carry.onFirst (client A w rp.e ms) (3*N+1)).andThenLin
    (RSARevealSelectedRecovery.machine rp bs ms))
noncomputable def inverter (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T : ℕ) (ms : List Bool) :=
  sample (post A rp bs ms) (2*rp.primeBits) rp.e b T ms

theorem driver (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T n y : ℕ) (ms : List Bool)
    (hn : 1<n) (hw : n<2^(2*rp.primeBits)) (hy : y<n) (hb : b<n) :
    let w:=2*rp.primeBits
    (inverter A rp bs b T ms).run (RSABlinderTrial.input w n y)=
      (RevocationTree.Batch.allCalls (RSARevealRetryMachine.machine w rp.e b T) (ms.map (RSARevealTableMachine.argWord w n y))).bind
        (fun rs => if []∈rs then PMF.pure [] else (post A rp bs ms).run (encodeTuple (toBits w n::toBits w y::rs))) := by
  exact sampling (post A rp bs ms) (2*rp.primeBits) rp.e b T n y ms hn hw hy hb
end Foundations.RSARevealInverter
