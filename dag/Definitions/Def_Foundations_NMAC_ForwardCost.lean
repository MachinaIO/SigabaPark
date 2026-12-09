import Definitions.Def_Foundations_NMAC_ForwardHandler
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! # Uniform cost of the outer PRF adversary, including its tape alphabet -/
set_option maxHeartbeats 4000000
namespace Foundations.NMAC.Forward.Cost
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open Foundations.MerkleBounds Foundations.MRoutine Foundations.GGMRoutine
open Foundations.Relay Foundations.InlineFwd Foundations.Cascade.Tape

structure Args where
  s : ℕ
  k : ℕ
  n : ℕ
  m : ℕ
  s' : ℕ
  pad : List Bool
  f : Impl PRF.sig
  A : Machine 1

def size (x : Args) := x.s+x.s'+x.k+x.n+x.m+x.pad.length+PRF.cost x.f+x.A.cost
abbrev P := Poly size
noncomputable def M (x : Args) := transform x.s x.k x.n x.m x.pad x.f x.A.time
noncomputable def H (x : Args) := handler (M x) x.A.time x.k x.n
def pw (x : Args) := PrefixFreePRF.paramsWord (pN x.s x.k x.n x.m x.s')
noncomputable def B (x : Args) := Forward.machine (H x) x.A (pw x)

private theorem hiMax {f g : Args → ℕ} (hf : P f) (hg : P g) : P (fun x => max (f x) (g x)) :=
  (hf.add hg).of_le (fun x => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

private theorem szN {f : Args → ℕ} (hf : P f) : P (fun x => Nat.size (f x)) :=
  hf.of_le (fun x => size_le_self'' _)

local macro "cert" : tactic => `(tactic|
  repeat' first
    | with_reducible assumption
    | with_reducible exact MerkleBounds.const _
    | with_reducible apply szN
    | with_reducible apply hiMax
    | with_reducible apply Poly.pow
    | with_reducible apply Poly.add
    | with_reducible apply Poly.mul)

theorem cost : P (fun x => (B x).cost) := by
  have s : P Args.s := linear fun x => by unfold size; omega
  have ss : P Args.s' := linear fun x => by unfold size; omega
  have k : P Args.k := linear fun x => by unfold size; omega
  have n : P Args.n := linear fun x => by unfold size; omega
  have m : P Args.m := linear fun x => by unfold size; omega
  have pad : P (fun x => x.pad.length) := linear fun x => by unfold size; omega
  have ac : P (fun x => x.A.cost) := linear fun x => by unfold size; omega
  have fc : P (fun x => (x.f.machine PRF.Alg.eval).cost) := linear fun x => by unfold size PRF.cost Machine.cost; omega
  have T : P (fun x => x.A.time) := ac.of_le (fun x => by unfold Machine.cost; omega)
  have W : P (fun x => (baseW x.s x.k x.n).length) := by
    simp only [baseW,baseP,prfP,PRF.paramsWord,PRFMAC.length_four,unary,List.length_replicate]; cert
  have cb : P (fun x => bound (baseW x.s x.k x.n) [] x.k x.n x.m) := by
    simp only [bound,List.length_nil]; cert
  let z := fun x : Args => (baseW x.s x.k x.n).length + bound (baseW x.s x.k x.n) [] x.k x.n x.m
    + x.m + (x.f.machine PRF.Alg.eval).cost + 1
  have hz : P z := by unfold z; cert
  obtain ⟨K,e,hm⟩ := cost_machine_uniform
  have cc : P (fun x => (core x.s x.k x.n x.m x.f).cost) := by
    apply Poly.of_le (g := fun x => (GlueP.wordMP (Turing.MultiTapeTM.frame [])).cost + K*(z x)^e)
    · cert
    · intro x
      unfold core
      split
      · omega
      · apply (hm _ _ _ _ (z x) (by unfold z; omega) (by unfold z; omega) (by unfold z; omega)
          (by unfold z; omega) (by unfold z; omega)).trans
        omega
  have bd : P (fun x => budget x.k x.A.time) := by unfold budget; cert
  have cm : P (fun x => (checkMachine x.n x.m (budget x.k x.A.time)).cost) := by
    apply Poly.of_le _ (fun x : Args => cost_checkMachine x.n x.m (budget x.k x.A.time)); cert
  have km : P (fun x => (keyMachine x.k (budget x.k x.A.time)).cost) := by
    apply Poly.of_le _ (fun x : Args => cost_keyMachine x.k (budget x.k x.A.time)); cert
  have pm : P (fun x => (packMachine x.pad x.A.time (budget x.k x.A.time)).cost) := by
    apply Poly.of_le _ (fun x : Args => cost_packMachine x.pad x.A.time (budget x.k x.A.time)); cert
  have mc : P (fun x => (M x).cost) := by
    apply Poly.of_le _ (fun x : Args => Machine.cost_andThenLin_le_mul _ _)
    apply Poly.mul (Poly.mul (MerkleBounds.const _) km)
    apply Poly.of_le _ (fun x : Args => Carry.cost_carry_le _ _ _ _)
    unfold Carry.carryFactor Carry.onFirstFactor
    cert
  have E : P (fun x => 2*x.k+1) := by cert
  have xx : P (fun x => XX x.A.time (2*x.k+1) (M x)) := by unfold XX; cert
  have st : P (fun x => Fintype.card (H x).State) := by
    have hh (x : Args) : Fintype.card (H x).State =
        (routM x.A.time (2*x.k+1) (M x) 0).states + (12 + install.size) := by
      rw [← Nat.card_eq_fintype_card]
      change Nat.card ((routM _ _ _ 0).State ⊕ (_ ⊕ install.State)) = _
      rw [Nat.card_sum,Nat.card_sum,natCard_queryPhase,Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card,Prog.card_state]
    apply Poly.of_le _ (fun x : Args => (hh x).le.trans (Nat.add_le_add_right (states_routM_le ..) _))
    cert
  have ht : P (fun x => (H x).time) := by
    apply Poly.of_le _ (fun x : Args => Nat.add_le_add (tT_le x.A.time (2*x.k+1) (M x))
      (Nat.add_le_add_left
        (timeBoundT_le_pcount install (show install.LoopFree from ⟨trivial,trivial⟩)
          (fun _ => 2*x.n+x.A.time+(2*x.k+1)+2) (fun _ => le_rfl)) (queryTime x.n x.A.time)))
    unfold queryTime
    cert
  have tape : P (fun x => (M x).tapes) := mc.of_le (fun x => tapes_le' _)
  have powT : P (fun x => 3^(2*1+2+(42+mTapes (M x)))) := by
    have hp := mc.of_le (fun x => pow_tapes_le' (M x))
    have eqn (x : Args) : 3^(2*1+2+(42+mTapes (M x))) = 3^49*(3^(M x).tapes)^2 := by
      rw [show 2*1+2+(42+mTapes (M x)) = 49 + 2*(M x).tapes by unfold mTapes;omega,pow_add,pow_mul']
    simp only [eqn]; cert
  have nt : P (fun x => 2*1+2+(42+mTapes (M x))) := by unfold mTapes; cert
  have Z : P (fun x => 1+∑ o : Fin 1, (9+((H₀ (fun _ : Fin 1 => H x)) o).states)) := by
    simp only [Fin.sum_univ_one]
    change P (fun x => 1+(9+Fintype.card (Option (H x).State)))
    simp only [Fintype.card_option]; cert
  have ld : P (fun x => linDescFactor (H₀ (fun _ : Fin 1 => H x))) := by unfold linDescFactor; cert
  have lf : P (fun x => fwdFactor0 (fun _ : Fin 1 => H x) (H x).time x.A.time 0) := by
    unfold fwdFactor0 linFactor; cert
  have pwl : P (fun x => (pw x).length) := by
    simp [pw,pN,nmacParams,pFn,prfP,PrefixFreePRF.paramsWord,Glue.length_encodeTuple,unary]; cert
  apply Poly.of_le _ (fun x : Args => cost_machine (H x) x.A (pw x))
  cert

end Foundations.NMAC.Forward.Cost
