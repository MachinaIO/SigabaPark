import Definitions.Def_Foundations_GeneralLamportNativeBound
import Definitions.Def_Foundations_FixedScheduleMachine

/-! The native oracle interfaces for both general Lamport reductions. The PRF
machine passes the concatenated fixed-width replies to a closed machine. The
inverter passes its unique challenged image to a closed machine and retains
the challenger's state through the native preimage check. -/
namespace Foundations.GeneralLamport.Native.Ports
open SigabaNeo Cslib
abbrev W := List Bool

noncomputable def prf (a : Config) (C : Machine) : Machine 1 :=
  FixedScheduleMachine.scan a.ids a.p.outLen C

theorem replies (p : PRF.Params) (xs : List W) (g : W → PMF W) (f : W → W)
    (hi : ∀ x∈xs,x.length=p.inLen) (hf : ∀ x∈xs,g x=PMF.pure (f x))
    (hw : ∀ x∈xs,(f x).length=p.outLen) :
    FixedScheduleMachine.answers (PRF.evalOracle p.inLen g) p.outLen xs () =
      PMF.pure ((xs.map f).flatten,()) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [FixedScheduleMachine.answers,PRF.evalOracle,hi x (.head ..),hf x (.head ..),
      ih (fun z hz => hi z (.tail _ hz)) (fun z hz => hf z (.tail _ hz))
        (fun z hz => hw z (.tail _ hz)),List.take_of_length_le (hw x (.head ..)).le]

theorem prf_run (a : Config) (C : Machine) (g : W → PMF W) (f : W → W)
    (hf : ∀ x∈a.ids,g x=PMF.pure (f x)) (hw : ∀ x∈a.ids,(f x).length=a.p.outLen) :
    (prf a C).runWith (PRF.evalOracle a.p.inLen g) (PRF.paramsWord a.p) () =
      (C.run (a.ids.map f).flatten).map (·,()) := by
  rw [prf,FixedScheduleMachine.scan_run,replies a.p a.ids g f a.inputs hf hw,PMF.pure_bind]

noncomputable def ow (a : Config) (C : Machine) : Machine 1 :=
  QFetchU.machine [true] a.p.outLen C

theorem ow_cost (a : Config) (C : Machine) : (ow a C).cost ≤
    (3+3*(a.p.outLen+4)*(7+(a.p.outLen+4)))*C.cost := by
  simpa [ow,QFetchU.factor,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
    QFetchU.machine_cost [true] a.p.outLen C

theorem ow_run (a : Config) (C : Machine) :
    IterOneWay.iowExp (Lamport.owParams a.level a.p.outLen) a.g (ow a C) =
      (Probability.PMF.uniformOfFintype (Hybrid.Bits a)).bind fun x =>
        let y := a.f (PRF.funWord x)
        (C.run y).map (Inversion.win a y) := by
  let O := IterOneWay.iowOracle (Lamport.owParams a.level a.p.outLen) a.g
  have law : O (Fin.last 0,[true]) none =
      (Probability.PMF.uniformOfFintype (Hybrid.Bits a)).map
        (fun x => (a.f (PRF.funWord x),some (a.f (PRF.funWord x)))) := Inversion.challenge a
  have len : ∀ r∈(O (Fin.last 0,[true]) none).support,r.1.length≤a.p.outLen := by
    rw [law]
    intro r hr
    obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact (a.images _ (PRF.funWord_length x)).le
  unfold IterOneWay.iowExp ow
  rw [QFetchU.machine_law [true] a.p.outLen O C none len,law,PMF.bind_map,PMF.bind_bind]
  congr 1;funext x
  simp only [Function.comp_apply,LamportR.runWith_closed,PMF.bind_map]
  rw [← PMF.bind_pure_comp]
  congr 1; funext z
  by_cases hz : z.length=a.p.outLen
  · simp only [if_pos (show z.length=(Lamport.owParams a.level a.p.outLen).len from hz),
      a.computes z hz,PMF.pure_map,Inversion.win,hz,true_and,Function.comp_apply]; simp [Lamport.owParams]
  · simp [Lamport.owParams,hz,Inversion.win]

end Foundations.GeneralLamport.Native.Ports
