import Definitions.Def_Foundations_SubsetSumSearch
import SigabaNeoStd.Machines.Compose.Steps

/-! A bounded observer with its finite coin tape in the transition control.
Every invocation starts at index zero so the parity queries reuse the
same coins. There are only T+1 copies of each original state. -/
namespace Foundations.SubsetSumReplay
open SigabaNeo SigabaNeo.Compose Cslib Cslib.Probability.PMF Turing Turing.MultiTapeMachine
variable {m : ℕ} {S : Type} (M : MultiTapePTM m Bool S (Fin 0)) {input : List Bool}

def step (b : Bool) (c : Config m Bool S (Fin 0) input) := match c.tapes.state with
  | none => c
  | some s => match M.tr s c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols b with
    | .step act sym mv => c.step act sym mv
    | .query o _ => o.elim0

def play (bs : List Bool) (c : Config m Bool S (Fin 0) input) := bs.foldl (fun z b => step M b z) c

theorem play_run (bs : List Bool) (c : Config m Bool S (Fin 0) input) :
    M.runConfigFromCoins noQ bs c = pure (play M bs c) := by
  induction bs generalizing c with
  | nil => rfl
  | cons b bs ih =>
    have e : M.runConfigFrom (pure b) noQ 1 c=pure (step M b c) := by
      cases h : c.tapes.state with
      | none => simp [step,MultiTapePTM.runConfigFrom,MultiTapeMachine.runConfigFrom,h]
      | some s =>
        simp only [step,MultiTapePTM.runConfigFrom,MultiTapeMachine.runConfigFrom,h,map_pure,pure_bind]
        cases M.tr s c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols b with
        | step => rfl
        | query o _ => exact o.elim0
    rw [MultiTapePTM.runConfigFromCoins_cons,e,pure_bind,ih]
    rfl

def index (T i : ℕ) : Fin (T+1) := ⟨min i T,by omega⟩
def ptm (bs : List Bool) : MultiTapePTM m Bool (Fin (bs.length+1) × S) (Fin 0) where
  initial := (index bs.length 0,M.initial)
  tr := fun p a w o _ => (M.tr p.2 a w o (bs[p.1.val]?.getD false)).mapState
    (fun s => (index bs.length (p.1.val+1),s))

theorem pinned (bs : List Bool) (i : ℕ) (xs : List Bool) (h : xs=bs.drop i)
    (c : Config m Bool S (Fin 0) input) :
    law (ptm M bs) xs.length (c.mapState (fun s => (index bs.length i,s))) =
      PMF.pure ((play M xs c).mapState (fun s => (index bs.length (i+xs.length),s))) := by
  induction xs generalizing i c with
  | nil => simp [play]
  | cons b xs ih =>
    have hi : i<bs.length := by
      have := congrArg List.length h; simp at this; omega
    have hb : bs[i]?.getD false=b := by
      have he := congrArg (fun x : List Bool => x[0]?) h
      simpa using (congrArg (fun z : Option Bool => z.getD false) he.symm)
    have hx : xs=bs.drop (i+1) := by simpa [List.drop_drop] using congrArg (List.drop 1) h
    let e := fun s : S => (index bs.length i,s)
    let e' := fun s : S => (index bs.length (i+1),s)
    have one : law (ptm M bs) 1 (c.mapState e)=PMF.pure ((step M b c).mapState e') := by
      cases hs : c.tapes.state with
      | none =>
        rw [law_halted _ _ _ (by simp [hs])]
        simp only [step,hs]
        congr 1
        cases c with | mk tapes channels =>
          cases tapes; simp_all [Config.mapState,Cfg.mapState]
      | some s =>
        cases ht : M.tr s c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols b with
        | query o _ => exact o.elim0
        | step act sym mv =>
          simp only [step,hs,ht]
          apply (law_one_det _ _ (q:=e s) (by simp [hs]) {act with state := act.state.map e'} sym mv ?_).trans
          · rfl
          · intro bit
            change (M.tr s c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols (bs[(index bs.length i).val]?.getD false)).mapState (fun s => (index bs.length ((index bs.length i).val+1),s)) = _
            simp [index,Nat.min_eq_left hi.le,hb,ht,Action.mapState,e']
    rw [List.length_cons,Nat.add_comm xs.length 1,law_add,one,PMF.pure_bind,ih (i+1) hx]
    simp [play,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

noncomputable def machine (A : Machine) (bs : List Bool) := Machine.ofPTMOps (ptm A.machine bs) bs.length
def output (A : Machine) (bs input : List Bool) :=
  (play A.machine bs (A.machine.initialConfig input)).tapes.output

theorem law_machine (A : Machine) (bs input : List Bool) :
    (machine A bs).run input=PMF.pure (output A bs input) := by
  rw [machine,Machine.run_ofPTMOps']
  have h := pinned A.machine bs 0 bs (by simp) (A.machine.initialConfig input)
  change PMF.map _ (law _ _ ((A.machine.initialConfig input).mapState _)) = _
  rw [h,PMF.pure_map]
  rfl

theorem average (A : Machine) (input : List Bool) : A.run input =
    (BitString.uniformList A.time).map (fun bs => output A bs input) := by
  rw [Machine.run_eq_law,law,ProbComp.eval,MultiTapePTM.interpret_runConfigFrom_eq_coins _ _ _ _ (ProbComp.eval_uniform Bool)]
  simp only [play_run,OracleComp.interpret_pure,Probability.PMF.monad_pure_eq_pure,PMF.bind_pure_comp,PMF.map_comp]
  change ((BitString.uniformList A.time).bind (PMF.pure ∘ (fun bs => play A.machine bs (A.machine.initialConfig input)))).map _ = _
  rw [PMF.bind_pure_comp,PMF.map_comp]
  rfl

def budget (A : Machine) (T : ℕ) :=
  let N := (T+1)*A.states
  T+6*N*3^A.tapes*Machine.entryBits A.tapes N 0

theorem cost (A : Machine) (bs : List Bool) : (machine A bs).cost=budget A bs.length := by
  simp [budget,machine,Machine.cost,Machine.descLen,Machine.ofPTMOps,Fintype.card_prod]

end Foundations.SubsetSumReplay
