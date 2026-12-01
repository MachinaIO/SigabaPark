import Definitions.Def_Foundations_CramerShoup_RedQueryPhase
import Definitions.Def_Foundations_IDRequestRoute

/-! # A conditional external port for a routed verifier request
Tape 36 receives the dispatcher output. Only the external branch appends the reply budget.
The local branch leaves every tape intact. The external branch preserves the
saved registers and puts the bounded reply on tape 37. -/
namespace Foundations.IDOptionalPort
open SigabaNeo Cslib Turing EtMR ElGamalM MRoutine CSM.QueryPhase
open SigabaNeo.Tape SigabaNeo.Tape.Prog
abbrev W := List Bool
def port (lim : ℕ) : Option W → W
  | none => []
  | some w => MultiTapeTM.frame w ++ List.replicate lim true
def effect {ops : ℕ} (M : Machine) (op : Fin ops) (lim : ℕ) (q : W) (v : Store 42) :
    Option W → Call (n:=nT M) (ops:=ops)
  | none => pure (G M q v)
  | some w => (fun r : W => G M q (Function.update v 37 (r.take lim))) <$> ProbOracleComp.query (op,w)
open SigabaNeo.Tape SigabaNeo.Tape.Prog
def budget (lim : ℕ) : Prog 42 := NumberKit.emitW 36 (List.replicate lim true)
noncomputable def routed {ops : ℕ} (M : Machine) (op : Fin ops) (lim : ℕ) :=
  MultiTapePTM.branch (eW M 36) ((view ops M (budget lim)).seq (queryPhase op (eQ M)))
    (MultiTapePTM.ofDeterministic (Tape.haltTM (nT M)))
def ticks (B lim : ℕ) := timeBoundT (budget lim) (fun _ => B)+queryTime B lim+2
theorem routed_executes {ops : ℕ} (M : Machine) (op : Fin ops) (lim B : ℕ) (q : W) (v : Store 42)
    (req : Option W) (routedWord : v 36=IDRequestRoute.optionWord req) (fit : Fits v (fun _ => B))
    (out : v 37=[]) (mark : v 35=[]) :
    At (routed M op lim) (ticks B lim) (G M q v)
      (match req with
       | none => pure (G M q v)
       | some w => effect M op lim q (Function.update v 36 (port lim (some w))) (some w)) := by
  cases req with
  | none =>
    apply MultiTapePTM.RunsWords.branch_nil _ _ (by simp [routedWord,IDRequestRoute.optionWord])
    exact (Tape.runsWords_of_runFrom (Tape.haltTM_runFrom [] (G M q v) [])).mono (by omega)
  | some w =>
    have raw : v 36=MultiTapeTM.frame w := by simpa [IDRequestRoute.optionWord,encodeTuple_cons,encodeTuple_nil] using routedWord
    have hw := fit 36
    change (v 36).length ≤ B at hw
    rw [raw,Prog.length_frame] at hw
    have pre := at_view ops M (budget lim) (DHM.lf_emitW ..) (NumberKit.coinFree_emitW ..) B q v fit
    rw [budget,NumberKit.run_emitW,raw] at pre
    let v' := Function.update v 36 (port lim (some w))
    have call := at_query M op lim B q w v' (by simp [v',port]) (by omega)
      (by simpa [v'] using out) (by simpa [v'] using mark)
    apply MultiTapePTM.RunsWords.branch_ne_nil _ _ (by simp [raw,MultiTapeTM.frame])
    exact (thenPure pre call).mono (Nat.le_succ _)
theorem routed_resources {ops : ℕ} (M : Machine) (op : Fin ops) (B lim : ℕ) :
    let H := fwdF (routed M op lim) (ticks B lim)
    H.time ≤ (lim+1)*(2*(B+(lim+1))+5)+4*B+3*lim+14 ∧
      Fintype.card H.State ≤ 60*(lim+1)+16 := by
  constructor
  · have h := timeBoundT_le_pcount (budget lim) (DHM.lf_emitW ..) (fun _ => B) (fun _ => le_refl B)
    simp only [budget,DHM.pcount_emitW,List.length_replicate] at h
    change ticks B lim≤_
    unfold ticks budget queryTime
    omega
  · have h := DHM.size_le_of_loopFree (DHM.lf_emitW (36:Fin 42) (List.replicate lim true))
    simp only [DHM.pcount_emitW,List.length_replicate] at h
    rw [states_fwdF]
    have queryStates := natCard_queryPhase
    simp only [Nat.card_sum] at queryStates
    simp only [natCard_option',Nat.card_sum,natCard_queryPhase,natCard_prog,show Nat.card Unit=1 by simp,budget]
    omega
end Foundations.IDOptionalPort
