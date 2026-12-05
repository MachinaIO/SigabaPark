import Definitions.Def_Foundations_FSUniformSession
import CslibFrontier.Probability.UniformNat

/-! # Explicit dyadic slot sampler for the ROM one-session reduction
The tape samples exactly k private bits and interprets them as an unsigned
binary slot index. At k equal to the rounded-up logarithm of the native clock
plus the verifier query, every possible slot is covered. -/
namespace Foundations.FSIndexTape
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog ElGamalM GGMHM GlueP ROM SigmaProtocol
open scoped ENNReal

noncomputable def machine (k : ℕ) := parseCM [] k (.prim (.copy 41 38)) 0 0

theorem law (k : ℕ) : (machine k).run []=uniformWord k := by
  rw [machine,show ([] : Word)=encodeTuple [] from rfl,run_parseCM [] (by unfold Reserved; decide) _
    _ (by trivial) (by rfl) _ _ [] rfl (by simp) (by simp [encodeTuple_nil])]
  simp only [run_prim,Prim.apply,Function.update_self]
  exact PMF.map_id _

theorem cost (k : ℕ) : (machine k).cost≤KM*(3*k+4)^2 := by
  simpa [machine,pcount] using cost_parseCM_le ([] : List (Fin 42)) k
    (show (Prog.prim (.copy (41:Fin 42) 38)).LoopFree from trivial) 0 0

theorem coverage (T : ℕ) : T+1≤2^(Nat.clog 2 (T+1)) ∧ 2^(Nat.clog 2 (T+1))≤2*(T+1) := by
  refine ⟨Nat.le_pow_clog one_lt_two _,?_⟩
  generalize h : Nat.clog 2 (T+1)=k
  cases k with
  | zero => simp;omega
  | succ k =>
    have lt : k<Nat.clog 2 (T+1) := by omega
    have := Nat.pow_lt_of_lt_clog lt
    rw [pow_succ];omega

noncomputable def atIndex (h : ROM.Params) (p : SigmaProtocol.Params) (A : Machine 1) (x : Word) (j : ℕ) :=
  (FSNativeSnapshot.save A.machine (FSHistorySound.O h) FSNativeSession.finish A.time
      (A.machine.initialConfig x) empty j).bind fun n =>
    let cut := FSNativeSnapshot.decode A.machine FSNativeSession.finish n
    (FSMultiReplay.row p.chalLen (FSUniformSession.answer h A j cut)).map (cut,·)

noncomputable def game (h : ROM.Params) (p : SigmaProtocol.Params) (A : Machine 1) (x : Word) (k : ℕ) :=
  ((machine k).run []).bind (fun w => atIndex h p A x (BitString.binaryValue w))

theorem same (h : ROM.Params) (p : SigmaProtocol.Params) (A : Machine 1) (x : Word) (k : ℕ) :
    game h p A x k=FSUniformSession.game h p A x k := by
  have eq := congrArg (fun D => PMF.bind D (atIndex h p A x)) (BitString.uniformList_binaryValue k)
  simpa only [game,law,uniformWord,PMF.bind_map,Function.comp_def,FSUniformSession.game,atIndex] using eq

theorem stable (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (params : NIProof.Params) (J : ROMNIProof.Implementation)
    (law : FiatShamirROMVerifierLaw.Law h R p I params J) (len : h.outLen=p.chalLen) (A : Machine 1) :
    let k := Nat.clog 2 (A.time+1)
    (ROMNIProof.experiment h R params J A).toOuterMeasure
      {r | r.2=[true] ∧ ∃ a : R.Y, r.1=some (R.encY a) ∧ ¬R.InL a} ≤
      (2^k : ℕ)*(game h p A (NIProof.paramsWord R params) k).toOuterMeasure (FSOneSession.Wins R p I) := by
  dsimp only;rw [same]
  exact FSUniformSession.stable h R p I params J law len A
end Foundations.FSIndexTape
