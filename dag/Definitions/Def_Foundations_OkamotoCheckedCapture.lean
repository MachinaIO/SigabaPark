import Definitions.Def_Foundations_OkamotoPublicSample
import Definitions.Def_Foundations_SigmaOrRawGuardedInstall

/-! Feed the external base and public representation to both source and
checker. The private coordinates are retained separately by the caller. -/
set_option maxRecDepth 8192
namespace Foundations.OkamotoCheckedSource
open SigabaNeo Cslib ShamirRoot DLog SigmaShares IDHostCircuit
open SigmaOrRawFields (domain)
open OkamotoPublicRouting (pub)
def n (P : ZpParams) := limbs2 P.width P.width
noncomputable def capture (P : ZpParams) (A : Machine) :=
  IDHostPacket.pair (n P) ((root domain).gate (n P)) (SigmaParallel.stage A)
noncomputable def join : Wire domain := ((root domain).atField 0).cat ((root domain).atField 1)
noncomputable def source (P : ZpParams) (p : SigmaProtocol.Params) (A : Machine) :=
  let f := capture P A
  seq f (seq (join.gate f.bound) (SigmaParallel.stage (Okamoto.PublicCheck.machineV P p)))
theorem width (P : ZpParams) (H Y : List Bool) (h : H.length=P.width) (y : Y.length=P.width) :
    (pub H Y).length=n P := by simp [pub,n,limbs2,Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil,h,y];omega
theorem packet (N : ℕ) (a b : List Bool) (fits : (encodeTuple [a,b]).length≤N) :
    (join.gate N).M.run (encodeTuple [a,b])=PMF.pure (a++b) := by
  let x : domain.D N := ⟨_,fits⟩
  apply (join.run N x).trans
  apply congrArg PMF.pure
  change ((root domain).atField 0).value N x++((root domain).atField 1).value N x=_
  simp only [value_at]
  change nth 0 (encodeTuple [a,b])++nth 1 (encodeTuple [a,b])=_
  simp [nth_tuple,List.getD]
private theorem forward (f g : Stage) (C A : Machine) (w : List Bool)
    (capt : f.M.run w=(A.run w).map (fun z => encodeTuple [w,z]))
    (joined : ∀ z,(encodeTuple [w,z]).length≤f.bound → g.M.run (encodeTuple [w,z])=PMF.pure (w++z)) :
    (f.M.andThenLin (g.M.andThenLin C)).run w=(A.run w).bind fun z => C.run (w++z) := by
  rw [Machine.run_andThenLin,capt,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  have lim := IDHostPacket.size_of_support f w (encodeTuple [w,z]) (by rw [capt];exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩)
  simp only [Function.comp_apply,Machine.run_andThenLin,joined z lim,PMF.pure_bind]
theorem run (P : ZpParams) (p : SigmaProtocol.Params) (A : Machine) (w : List Bool) (fit : w.length=n P) :
    (source P p A).M.run w=(A.run w).bind fun z => (Okamoto.PublicCheck.machineV P p).run (w++z) := by
  let x : domain.D (n P) := ⟨w,fit.le⟩
  let f := capture P A
  have cap : f.M.run w=(A.run w).map (fun z => encodeTuple [w,z]) := by
    change (IDHostPacket.pair (n P) ((root domain).gate (n P)) (SigmaParallel.stage A)).M.run w=_
    have init : ((root domain).gate (n P)).M.run w=PMF.pure w := (root domain).run _ x
    rw [IDHostPacket.pair_run _ _ _ _ fit.le,init,PMF.pure_bind];rfl
  exact forward f (join.gate f.bound) (Okamoto.PublicCheck.machineV P p) A w cap (packet f.bound w)
end Foundations.OkamotoCheckedSource
