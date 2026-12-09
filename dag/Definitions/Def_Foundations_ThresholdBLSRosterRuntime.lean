import Definitions.Def_Foundations_ThresholdBLSRosterInstall
import Definitions.Def_Foundations_ThresholdBLSRosterDraw

/-! A single ordinary-key installer executes the original first-stage machine and installs its private runtime victim bitmap, dimension and state. -/
namespace Foundations.ThresholdBLSRosterRuntime
open SigabaNeo Cslib Pairing ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSSource
open ThresholdBLSTwistPorts (pointSize point_len)
open SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cascade.PacketChain ShamirRoot
open ThresholdBLSRosterDraw (draw)
variable (P : Certified.Params) (n : ℕ)
def zeroWide := toBits (ThresholdBLSSetupMatrix.wordWidth P) 0
def zeroNarrow := encodeTuple [bits P 0]
noncomputable def install (B : ℕ) := chain (ThresholdBLSRosterRoutes.unpack B) fun L =>
  chain (ThresholdBLSRosterRoutes.select L) (ThresholdBLSRosterInstall.machine n (pointSize P) (zeroWide P) (zeroNarrow P))

def record (c : Choice) (pk : W) (r : Fin n → F P) := encodeTuple [[],
  ThresholdBLSVictimPrefix.result (zeroWide P).length (zeroWide P) c.bits (ThresholdBLSRosterDraw.wide P n r),
  encodeTuple [c.state,ThresholdBLSVictimPrefix.result (2*pointSize P+1) (encodeTuple [pk]) c.bits (ThresholdBLSRosterDraw.pub P n r),
    ThresholdBLSVictimPrefix.result (zeroNarrow P).length (zeroNarrow P) c.bits (ThresholdBLSRosterDraw.narrow P n r)]]

theorem install_run (B : ℕ) (c : Choice) (pk : W) (r : Fin n → F P) (hk : pk.length=pointSize P)
    (hn : c.bits.length≤n) (h : (encodeTuple [c.word,draw P n pk r]).length≤B) :
    (install P n B).M.run (encodeTuple [c.word,draw P n pk r])=PMF.pure (record P n c pk r) := by
  let ps := ThresholdBLSRosterDraw.pub P n r
  let ws := ThresholdBLSRosterDraw.wide P n r
  let ns := ThresholdBLSRosterDraw.narrow P n r
  have lens := ThresholdBLSRosterDraw.lens P n pk r hk
  change [ps.length,ws.length,pk.length,ns.length]=[n*(2*pointSize P+1),ThresholdBLSSetupMatrix.wordWidth P*n,
    pointSize P,n*(2*k P+1)] at lens
  simp only [List.cons.injEq,true_and,and_true] at lens
  have eq : c.word++draw P n pk r=encodeTuple [List.replicate c.n true,List.replicate c.d true,c.bits,c.state,ps,ws,pk,ns] := by
    simp [Choice.word,draw,encodeTuple_cons,encodeTuple_nil,List.append_assoc,ps,ws,ns]
  apply pure_chain _ _ _ _ (ThresholdBLSRosterRoutes.unpack_run B _ _ h)
  intro hl
  rw [eq] at hl ⊢
  apply pure_chain _ _ _ _ (ThresholdBLSRosterRoutes.select_run _ _ _ _ _ _ _ _ _ hl)
  intro h1
  apply ThresholdBLSRosterInstall.run _ _ _ _ _ _ _ _ _ _ _ h1 hn hk
  · exact lens.1.le
  · simp [zeroWide,lens.2.1,Nat.mul_comm]
  · simp [zeroNarrow,GGM.length_encodeTuple',bits,lens.2.2.2]

noncomputable def machine (t : ℕ) (A : Machine) (input : W) :=
  let D := ThresholdBLSRosterDraw.machine P n t A input
  D.andThenLin (install P n D.time).M

theorem post (E : Machine) (t : ℕ) (A : Machine) (input : W) (k : F P) :
    ((ThresholdBLSRosterDraw.machine P n t A input).andThenLin E).run (P.val.g2 k.val)=
      (A.run input).bind fun raw => (ThresholdBLSCoins.vector P t).bind fun r =>
        E.run (encodeTuple [raw,draw P n (P.val.g2 k.val) r]) := by
  rw [Machine.run_andThenLin,ThresholdBLSRosterDraw.law,PMF.bind_bind]
  simp only [PMF.bind_map,Function.comp_def]

theorem game (t : ℕ) (A : Machine) (input : W) (k : F P) :
    let pk := P.val.g2 k.val
    let B := (ThresholdBLSRosterDraw.machine P n t A input).time
    (machine P n t A input).run pk=(A.run input).bind fun raw =>
      (ThresholdBLSCoins.vector P t).bind fun r => (install P n B).M.run (encodeTuple [raw,draw P n pk r]) := by
  exact post P n _ t A input k

end Foundations.ThresholdBLSRosterRuntime
