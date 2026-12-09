import Definitions.Def_Foundations_OPRFReceiverSession
import Definitions.Def_Foundations_ThresholdGSShareWireTape
import Definitions.Def_Foundations_QFetchU

/-! # Clocked online receiver calls for §11.6.3, conditioned on the nonce pair

The first two-port tape fetches H₁(x), computes the blinded request from the
actual reply, sends it and returns the sender's answer. The last one-port tape
takes that answer as input, unblinds it and asks H₂ on the framed input/group
pair. These conditional machines expose the calls and state of the receiver
while distinguishing nonce storage from nonce sampling. -/
namespace Foundations.OPRFReceiverNativeCalls
open SigabaNeo Cslib RSAHashWires RSAHashStages ShamirRoot OPRFReceiverArithmetic
open OPRFRegisterPower (num)

def packetExpr (w g r t : ℕ) := tuple [.input,lit w g,lit w r,lit w t]
noncomputable def packetStage (w g r t : ℕ) := routeN w [] (packetExpr w g r t)

theorem packet_run (w a g r t : ℕ) :
    (packetStage w g r t).M.run (num w a) = PMF.pure (packet w a g r t) := by
  rw [packetStage,routeN,routing _ _ _ _ (by simp [num])]
  simp [packetExpr,lit,packet,eval]

noncomputable def first (x : List Bool) (w p g r t : ℕ) : Machine 2 :=
  let B := seq (packetStage w g r t) (blind w p)
  OutQ.outQuery (ThresholdOracleClock.machine (QFetchU.machine x w B.M)) w

noncomputable def finalPacket (w : ℕ) (x : List Bool) := routeN w [] (tuple [.literal x,.input])

noncomputable def last (x : List Bool) (w p q u r t L : ℕ) : Machine 1 :=
  let B := seq (packetStage w u r t) (seq (unblind w p q) (finalPacket w x))
  OutQ.outQuery (ThresholdOracleClock.machine B.M) L

/-- Native word handlers encode group replies on w bits. -/
noncomputable def firstHost {S : Type} (w : ℕ) (h : List Bool → StateT S PMF ℕ)
    (sender : List Bool → StateT S PMF ℕ) (o : Fin 2 × List Bool) (s : S) :=
  ((if o.1=0 then h else sender) o.2 s).map fun y => (num w y.1,y.2)

theorem first_run {S : Type} (x input : List Bool) (w p g r t : ℕ) (room : 2*p≤2^w)
    (hp : 1<p) (hg : g<p) (hr : r<2^w) (ht : t<2^w) (h sender : List Bool → StateT S PMF ℕ)
    (s : S) (small : ∀ y ∈ (h x s).support,y.1<p) :
    (first x w p g r t).runWith (firstHost w h sender) input s =
      (h x s).bind fun y => (sender (num w ((y.1^r%p)*g^t%p)) y.2).map fun z => (num w z.1,z.2) := by
  let O := firstHost w h sender
  rw [first,OutQ.runWith_outQuery _ _ O _ _ (ThresholdOracleClock.halts _ _ _ _) (by
    intro b s' y hy
    obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    simp [num]),ThresholdOracleClock.law,QFetchU.machine_law _ _ _ _ _ (by
    intro y hy;obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy;simp [num])]
  simp only [O,firstHost,Fin.last_zero,Fin.castSucc_zero,ite_true,Fin.isValue,LamportR.runWith_closed,
    PMF.bind_map,PMF.bind_bind,Function.comp_def]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  rw [followed _ _ _ _ (packet_run ..),blind_run w p _ g r t room hp (small z hz) hg hr ht,
    PMF.pure_bind]
  rfl

theorem last_run {S : Type} (x : List Bool) (w p q z u r t L : ℕ) (room : 2*p≤2^w)
    (hp : 1<p) (hq : 1<q) (qp : q≤p) (hz : z<p) (hu : u<p) (hr : r<q) (ht : t<2^w)
    (hash : List Bool → StateT S PMF (List Bool)) (s : S)
    (cap : ∀ x s',∀ y ∈ (hash x s').support,y.1.length≤L) :
    (last x w p q u r t L).runWith (fun o => hash o.2) (num w z) s =
      hash (encodeTuple [x,num w ((z*(u^(q-1)%p)^t%p)^(r^(q-2)%q)%p)]) s := by
  rw [last,OutQ.runWith_outQuery _ _ _ _ _ (ThresholdOracleClock.halts _ _ _ _) cap,
    ThresholdOracleClock.law,LamportR.runWith_closed,followed _ _ _ _ (packet_run ..),
    followed _ _ _ _ (unblind_run w p q z u r t room hp hq qp hz hu hr ht),
    finalPacket,routeN,routing _ _ _ _ (by simp [num]),PMF.pure_map,PMF.pure_bind]
  simp [eval]

end Foundations.OPRFReceiverNativeCalls
