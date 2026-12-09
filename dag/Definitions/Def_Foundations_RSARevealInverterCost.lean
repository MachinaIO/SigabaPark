import Definitions.Def_Foundations_RSARevealRuntimeCost
import Definitions.Def_Foundations_RSARevealInverter
import Definitions.Def_Foundations_Impl_GGM_HMain
/-! # End-to-end resource accounting for the native RSA reveal inverter
The fixed equipment consists of the retry and recovery devices, the timeout
test and the public tape layouts. One coefficient and one degree cover every
choice of equipment and every adaptive client. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
namespace Foundations.RSARevealInverterCost
open SigabaNeo Cslib RSAHashStages RSAHashWires MerkleBounds
structure Arg where
  A : Machine 1
  rp : RSA.Params
  bs : Finset ℕ
  b : ℕ
  T : ℕ
  ms : List Bool
def w (x : Arg) := 2*x.rp.primeBits
def k (x : Arg) := x.ms.length
def N (x : Arg) := RSARevealTimeoutDriver.size (w x) (k x)
noncomputable def retry (x : Arg) := RSARevealRetryMachine.machine (w x) x.rp.e x.b x.T
noncomputable def recover (x : Arg) := RSARevealSelectedRecovery.machine x.rp x.bs x.ms
noncomputable def inputR (x : Arg) := route [w x,w x] (RSARevealSampledDriver.prep (w x) x.ms)
noncomputable def pre (x : Arg) := route (w x::w x::List.replicate (k x) (w x)) (RSARevealAccepted.prepare (w x) x.ms)
noncomputable def mid (x : Arg) := route (RSARevealAccepted.widths (w x) x.ms++List.replicate (k x) (2*w x+1)) (RSARevealAccepted.finishExpr (w x) (k x))
noncomputable def dup (x : Arg) := routeN (N x) [] RSARevealInverter.dupExpr
noncomputable def drop (x : Arg) := routeN (N x+1) [] (.drop 1 .input)
noncomputable def blank := routeN 1 [] (.literal [])
noncomputable def fixed (x : Arg) := w x+k x+x.rp.e.size+(retry x).cost+(recover x).cost+
    (RSARevealTimeoutDriver.tag (w x) (k x)).cost+(inputR x).bound+(pre x).bound+(mid x).bound+(dup x).bound+(drop x).bound
noncomputable def size (x : Arg) := x.A.cost+fixed x
abbrev P := Poly size

private theorem seq {M Q : Arg → Machine} (a : P (fun x => (M x).cost)) (b : P (fun x => (Q x).cost)) :
    P (fun x => ((M x).andThenLin (Q x)).cost) :=
  (((const 500000).mul a).mul b).of_le (fun _ => Machine.cost_andThenLin_le_mul ..)

private theorem bat {M Q : Arg → Machine} {F K t : Arg → ℕ} (a : P (fun x => (M x).cost)) (b : P (fun x => (Q x).cost))
    (f : P F) (n : P K) (l : P t) : P (fun x => (RevocationTree.Batch.machine (M x) (Q x) (F x) (K x) (t x)).cost) := by
  let cap := fun x => RevocationTree.Batch.capacity (F x) (K x+t x)
  have hc : P cap := (n.add l).mul (((const 2).mul f).add (const 1))
  have rot : P (fun x => (RevocationTree.Batch.rotate (cap x)).cost) :=
    ((const _).mul ((((const 16).mul hc).add (const 20)).pow 2)).of_le (fun _ => RevocationTree.Batch.rotate_cost ..)
  apply Poly.of_le _ (fun (x : Arg) => RevocationTree.Batch.machine_cost (M x) (Q x) (F x) (K x) (t x))
  apply Poly.mul _ (a.pow 6)
  exact ((const _).mul (((((hc.add n).add rot).add b).add (const 1)).pow 8)).of_le (fun _ => GGMHM.loopC_le ..)

private theorem extBound (k : ℕ) : (GGMExt.extM k).cost ≤ 200*((k+10)*(k+10))+GGMExt.extDescLen := by
  change GGMExt.extClock k+(GGMExt.extM k).descLen≤_;rw [GGMExt.descLen_extM];rfl

theorem complete : ∃ C d : ℕ,∀ x : Arg,(RSARevealInverter.inverter x.A x.rp x.bs x.b x.T x.ms).cost≤C*(size x+1)^d := by
  change P _
  have hw : P w := linear (fun x => by unfold size fixed;omega)
  have hk : P k := linear (fun x => by unfold size fixed;omega)
  have he : P (fun x => x.rp.e.size) := linear (fun x => by unfold size fixed;omega)
  have ha : P (fun x => x.A.cost) := linear (fun x => by unfold size fixed;omega)
  have hn : P N := (hk.add (const 2)).mul (((const 2).mul hw).add (const 1))
  have hretry : P (fun x => (retry x).cost) := linear (fun x => by unfold size fixed;omega)
  have hrec : P (fun x => (recover x).cost) := linear (fun x => by unfold size fixed;omega)
  have htag : P (fun x => (RSARevealTimeoutDriver.tag (w x) (k x)).cost) := linear (fun x => by unfold size fixed;omega)
  have hinputR : P (fun x => (inputR x).M.cost) := (show P (fun x => (inputR x).bound) from linear (fun x => by unfold size fixed;omega)).of_le (fun x => (inputR x).cost)
  have hpre : P (fun x => (pre x).M.cost) := (show P (fun x => (pre x).bound) from linear (fun x => by unfold size fixed;omega)).of_le (fun x => (pre x).cost)
  have hmid : P (fun x => (mid x).M.cost) := (show P (fun x => (mid x).bound) from linear (fun x => by unfold size fixed;omega)).of_le (fun x => (mid x).cost)
  have hdup : P (fun x => (dup x).M.cost) := (show P (fun x => (dup x).bound) from linear (fun x => by unfold size fixed;omega)).of_le (fun x => (dup x).cost)
  have hdrop : P (fun x => (drop x).M.cost) := (show P (fun x => (drop x).bound) from linear (fun x => by unfold size fixed;omega)).of_le (fun x => (drop x).cost)
  have img : P (fun x => (RSARevealImageTape.machine (w x) x.rp.e).cost) :=
    ((const _).mul (((hw.add he).add (const 1)).pow 4)).of_le (fun x => RSARevealImageTape.cost ..)
  have hp : P (fun x => RSARevealAccepted.P (w x) (k x)) := hk.mul (((const 2).mul hw).add (const 1))
  have hs : P (fun x => RSARevealAccepted.S (w x) (k x)) := (((const 2).mul hp).add (const 1)).add
    (hk.mul (((const 2).mul (hw.add (const 1))).add (const 1)))
  obtain ⟨u,j,runtime⟩:=RSARevealRuntimeCost.simulator
  have rt := ((const u).mul (((((ha.add hp).add hs).add hk).add (const 1)).pow j)).of_le
    (fun x => runtime x.A (RSARevealAccepted.P (w x) (k x)) (RSARevealAccepted.S (w x) (k x)) (k x))
  have it := img.of_le (fun x => (RSARevealImageTape.machine (w x) x.rp.e).time_le_cost)
  have finish := seq hmid rt
  have acc : P (fun x => (RSARevealAccepted.machine x.A (w x) x.rp.e x.ms).cost) :=
    seq hpre (bat img finish ((it.add ((const 6).mul hw)).add (const 4)) hk hk)
  have acTime := acc.of_le (fun x => (RSARevealAccepted.machine x.A (w x) x.rp.e x.ms).time_le_cost)
  have ext : P (fun x => (GGMExt.extM (RSARevealAccepted.machine x.A (w x) x.rp.e x.ms).time).cost) := by
    exact (((const 200).mul ((acTime.add (const 10)).mul (acTime.add (const 10)))).add
      (const GGMExt.extDescLen)).of_le (fun x => extBound _)
  have client := seq acc ext
  have carryP := ((((const 4).mul (((const 3).mul hn).add (const 1))).add (const 15921400)).mul client).of_le
    (fun x => Carry.cost_onFirst_le (RSARevealInverter.client x.A (w x) x.rp.e x.ms) (3*N x+1))
  have post := seq hdup (seq carryP hrec)
  have good := seq hdrop post
  obtain ⟨c,e,choice⟩:=SigmaOrClosedChoice.uniform
  let pair := fun x : Arg => SigmaOrClosedChoice.Input.mk 0 (N x+1) 1
    ((drop x).M.andThenLin (RSARevealInverter.post x.A x.rp x.bs x.ms)) blank.M
  have arms : P (fun x => SigmaOrClosedChoice.size (pair x)) := ((((const 0).add (hn.add (const 1))).add (const 1)).add good).add (const blank.M.cost)
  have gate := seq htag (((const c).mul ((arms.add (const 1)).pow e)).of_le (fun x => choice (pair x)))
  have tr := hretry.of_le (fun x => (retry x).time_le_cost)
  exact seq hinputR (bat hretry gate ((tr.add ((const 4).mul hw)).add (const 2)) hk (const 2))

end Foundations.RSARevealInverterCost
