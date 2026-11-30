import Definitions.Def_Foundations_Cascade_ForwardPhases
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! # Uniform cost of the two-pass cascade forwarding machine

Re-entering the closed machine uses one work-tape bank. Its tape alphabet
contributes a fixed power of the machine description length.
-/
set_option maxHeartbeats 4000000
namespace Foundations.Cascade.ForwardCost
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open MerkleBounds MRoutine GGMRoutine Relay InlineFwd ForwardPhases NMAC.Forward

structure Args where
  M : Machine
  A : Machine 1
  E : ℕ
  H : ℕ
  R : ℕ
  pw : List Bool

def size (x : Args) := x.M.cost+x.A.cost+x.E+x.H+x.R+x.pw.length
abbrev P := Poly size
noncomputable def handler (x : Args) := routine x.M x.A.time x.E x.H x.R
noncomputable def reduction (x : Args) :=
  (fwdMachine (fun _ : Fin 1 => handler x) x.A [] (handler x).time x.R).fixInput x.pw

private theorem polySize {f : Args → ℕ} (h : P f) : P (fun x => Nat.size (f x)) :=
  h.of_le (fun _ => size_le_self'' _)
private theorem polyMax {f g : Args → ℕ} (h : P f) (h' : P g) : P (fun x => max (f x) (g x)) :=
  (h.add h').of_le (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

local macro "cert" : tactic => `(tactic|
  repeat' first
    | with_reducible assumption | with_reducible exact MerkleBounds.const _
    | with_reducible apply polySize | with_reducible apply polyMax
    | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul)

theorem uniform : P (fun x => (reduction x).cost) := by
  have mc : P (fun x => x.M.cost) := linear fun x => by unfold size; omega
  have ac : P (fun x => x.A.cost) := linear fun x => by unfold size; omega
  have e : P Args.E := linear fun x => by unfold size; omega
  have h : P Args.H := linear fun x => by unfold size; omega
  have r : P Args.R := linear fun x => by unfold size; omega
  have pw : P (fun x => x.pw.length) := linear fun x => by unfold size; omega
  have t : P (fun x => x.A.time) := ac.of_le (fun x => by unfold Machine.cost;omega)
  have b : P (fun x => x.R+x.E) := r.add e
  have p : P (fun x => packed x.R x.E) := by unfold packed;cert
  have xx : P (fun x => XX x.A.time x.E x.M) := by unfold XX;cert
  have xx' : P (fun x => XX x.A.time (packed x.R x.E) x.M) := by unfold XX;cert
  have pc : P (fun x => pcount (packP (x.R+x.E))) := by
    simp [packP,pcount,GGMHM.pcount_frmL];cert
  have ps : P (fun x => (packP (x.R+x.E)).size) := Poly.of_le ((MerkleBounds.const 60).mul pc)
    (fun x => size_le_pcount42 _ (pack_lf _))
  have st : P (fun x => Fintype.card (handler x).State) := by
    have heq (x : Args) : Fintype.card (handler x).State =
        ((routM x.A.time x.E x.M 0).states + (12 + install.size)) +
        ((packP (x.R+x.E)).size + (routM x.A.time (packed x.R x.E) x.M 0).states) := by
      rw [← Nat.card_eq_fintype_card]
      change Nat.card (((routM _ _ _ 0).State ⊕ (_ ⊕ install.State)) ⊕
        ((packP (x.R+x.E)).State ⊕ (routM _ _ _ 0).State)) = _
      rw [Nat.card_sum]
      congr 1
      · rw [Nat.card_sum,Nat.card_sum,natCard_queryPhase,Nat.card_eq_fintype_card,
          Nat.card_eq_fintype_card,Prog.card_state]
      · rw [Nat.card_sum,Nat.card_eq_fintype_card,Prog.card_state,Nat.card_eq_fintype_card]
    apply Poly.of_le _ (fun x : Args => (heq x).le.trans
      (Nat.add_le_add (Nat.add_le_add_right (states_routM_le ..) _) (Nat.add_le_add_left (states_routM_le ..) _)))
    cert
  have tt : P (fun x => tT x.A.time x.E x.M) := Poly.of_le (by cert) (fun x => tT_le ..)
  have tt' : P (fun x => tT x.A.time (packed x.R x.E) x.M) := Poly.of_le (by cert) (fun x => tT_le ..)
  have tail : P (fun x => tailTime x.H x.R x.E) := by
    apply Poly.of_le _ (fun x : Args => Nat.add_le_add_left
      (timeBoundT_le_pcount install (show install.LoopFree from ⟨trivial,trivial⟩)
        (fun _ => 2*x.H+x.R+x.E+2) (fun _ => le_rfl)) (queryTime x.H x.R))
    unfold queryTime; cert
  have pt : P (fun x => packTime (x.R+x.E)) := by
    apply Poly.of_le _ (fun x : Args => timeBoundT_le_pcount _ (pack_lf _) (fun _ => x.R+x.E) (fun _ => le_rfl))
    cert
  have ht : P (fun x => (handler x).time) := (tt.add tail).add (pt.add tt')
  have tape := mc.of_le (fun x => tapes_le' x.M)
  have powT : P (fun x => 3^(2*1+2+(42+mTapes x.M))) := by
    have hp := mc.of_le (fun x => pow_tapes_le' x.M)
    have eqn (x : Args) : 3^(2*1+2+(42+mTapes x.M)) = 3^49*(3^x.M.tapes)^2 := by
      rw [show 2*1+2+(42+mTapes x.M) = 49 + 2*x.M.tapes by unfold mTapes;omega,pow_add,pow_mul']
    simp only [eqn]; cert
  have nt : P (fun x => 2*1+2+(42+mTapes x.M)) := by unfold mTapes;cert
  have z : P (fun x => 1+∑ o : Fin 1, (9+((H₀ (fun _ : Fin 1 => handler x)) o).states)) := by
    simp only [Fin.sum_univ_one]
    change P (fun x => 1+(9+Fintype.card (Option (handler x).State)))
    simp only [Fintype.card_option];cert
  have ld : P (fun x => linDescFactor (H₀ (fun _ : Fin 1 => handler x))) := by unfold linDescFactor;cert
  have lf : P (fun x => fwdFactor0 (fun _ : Fin 1 => handler x) (handler x).time x.R 0) := by
    unfold fwdFactor0 linFactor;cert
  apply Poly.of_le _ (fun x : Args => (HMAC.RedInput.nmacRed_cost x.pw _).trans
    (Nat.mul_le_mul_left _ (cost_fwdMachine_le (fun _ : Fin 1 => handler x) x.A [] (handler x).time x.R)))
  simp only [List.length_nil]
  cert

end Foundations.Cascade.ForwardCost
