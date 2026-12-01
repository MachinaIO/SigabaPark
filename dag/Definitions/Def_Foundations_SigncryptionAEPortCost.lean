import Definitions.Def_Foundations_SigncryptionAEAdversary
import Definitions.Def_Foundations_ThresholdGSFlatRelayCost

/-! # Uniform tape costs for selected-pair AE adversaries in the ROM reduction
The padding carrier takes the maximum tape count over the internal machines.
The full public input, initial private store, and auxiliary transition tables
are charged. The two actual AE games have fixed channel counts. -/
namespace Foundations.SigncryptionAEPortCost
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open CSM MRoutine EtMR ElGamalM NonceRouteWorkspace ROM SigncryptionAEPorts GGMHM GlueP
open MerkleBounds
variable {n k : ℕ}
noncomputable def scale (M : Fin n → Machine) (T S L : ℕ) :=
  let B := T+S+L+1
  2+T+L+B+4*nn (carrier B)+4+(head B).cost+(tail B).cost+∑ j,(M j).cost

theorem factor (route : Fin n → Option (Fin k)) (M : Fin n → Machine) (S L : ℕ)
    (A : Machine n) (init : Word) :
    let Y := scale M A.time S L
    let coeff := 3^45+(n+1)*1000000+init.length
    let B := A.time+S+L+1
    let H := ports route M B A.time L
    InlineFwd.fwdFactor0 H (∑ j,(H j).time) L init.length * InlineFwd.wsFactor init.length ≤
      HashSignS.factK n k coeff*((n+1)*Y)^20 := by
  intro Y coeff B H
  let Z := (n+1)*Y
  have pos : 1≤Y := by dsimp [Y,scale];omega
  have big : Y≤Z := Nat.le_mul_of_pos_left _ (by omega)
  have one := pos.trans big
  have m (j : Fin n) : (M j).cost ≤ ∑ j,(M j).cost :=
    Finset.single_le_sum (fun a _ => Nat.zero_le ((M a).cost)) (Finset.mem_univ j)
  have res (j : Fin n) : (H j).time≤1000000*Y^2 ∧ Fintype.card (H j).State≤1000000*Y^2 := by
    cases e : route j with
    | none =>
      simp only [H,ports,e]
      apply RedJointCost.local_bound
      all_goals have := m j;dsimp [Y,scale,area,B];omega
    | some o =>
      simp only [H,ports,e]
      apply RedJointCost.exchange
      all_goals have := m j;dsimp [Y,scale,area,B];omega
  have sum (f : Fin n → ℕ) (h : ∀ j,f j≤1000000*Y^2) : ∑ j,f j≤n*1000000*Y^2 := by
    simpa [Nat.mul_assoc] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => h j)
  have yy : Y^2≤Z^4 := (Nat.pow_le_pow_left big 2).trans (Nat.pow_le_pow_right one (by decide))
  have cc : n*1000000 ≤ coeff := by dsimp [coeff];omega
  have sumBound := Nat.mul_le_mul cc yy
  have pw : 3^(tapes M B)≤Y := by
    have ms : ∀ j : Fin n,3^(M j).tapes≤Y := fun j =>
      (pow_tapes_le _).trans (by have := m j;dsimp [Y,scale];omega)
    have u : ∀ s : Finset (Fin n),3^(s.sup (fun j => (M j).tapes))≤Y := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using pos
      | insert j s hj ih =>
        rw [Finset.sup_insert]
        rcases max_choice (M j).tapes (s.sup (fun j => (M j).tapes)) with g|g <;> rw [show _ ⊔ _ = _ from g]
        · exact ms j
        · exact ih
    unfold SigncryptionAEPorts.tapes
    rcases max_choice (head B).tapes (max (tail B).tapes (Finset.univ.sup fun j => (M j).tapes)) with hh|hh
    · rw [hh];exact (pow_tapes_le _).trans (by dsimp [Y,scale,B];omega)
    · rw [hh]
      rcases max_choice (tail B).tapes (Finset.univ.sup fun j => (M j).tapes) with ht|ht
      · rw [ht];exact (pow_tapes_le _).trans (by dsimp [Y,scale,B];omega)
      · rw [ht];exact u _
  have tape : 3^(42+mTapes (pad M B))≤coeff*Z^4 := by
    change 3^(42+(tapes M B+tapes M B+1+2))≤_
    rw [show 42+(tapes M B+tapes M B+1+2)=45+tapes M B+tapes M B by omega,pow_add,pow_add,Nat.mul_assoc,←sq]
    exact Nat.mul_le_mul (by dsimp [coeff];omega) ((Nat.pow_le_pow_left pw 2).trans yy)
  have hl : L≤Z^4 := (show L≤Y by dsimp [Y,scale];omega).trans
    (big.trans (Nat.le_self_pow (by decide) _))
  have fac := HashSignS.factor_gen H (∑ j,(H j).time) L init.length coeff Z one
    ((sum _ (fun j => (res j).2)).trans sumBound) ((sum _ (fun j => (res j).1)).trans sumBound)
    (hl.trans (Nat.le_mul_of_pos_left _ (by dsimp [coeff];omega))) (by dsimp [coeff];omega) tape
  exact fac

theorem bound (route : Fin n → Option (Fin k)) (M : Fin n → Machine) (S L : ℕ)
    (A : Machine n) (input init : Word) :
    let Y := scale M A.time S L
    let coeff := 3^45+(n+1)*1000000+init.length
    (SigncryptionAEPorts.machine route M S L A input init).cost ≤
      HashSignS.factK n k coeff*((n+1)*Y)^20*(fixFactor input.length*A.cost) := by
  exact (InlineFwd.cost_fwdMachine_le _ (A.fixInput input) init _ _).trans
    (Nat.mul_le_mul (factor route M S L A init) (Machine.cost_fixInput_le A input))

structure Args (n k : ℕ) where
  route : Fin n → Option (Fin k)
  M : Fin n → Machine
  S : ℕ
  L : ℕ
  A : Machine n
  input : Word
  init : Word

def width (a : Args n k) := a.A.cost+a.S+a.L+a.input.length+a.init.length+∑ j,(a.M j).cost

noncomputable def budget (a : Args n k) :=
  HashSignS.factK n k (3^45+(n+1)*1000000+a.init.length)*((n+1)*scale a.M a.A.time a.S a.L)^20*
    (fixFactor a.input.length*a.A.cost)

set_option maxHeartbeats 900000 in
theorem polynomial (n k : ℕ) : ∃ C d : ℕ,∀ a : Args n k,budget a≤C*(width a+1)^d := by
  let W := @width n k
  have c (i : ℕ) : Poly W (fun _ => i) := MerkleBounds.const i
  have ac : Poly W (fun a => a.A.cost) := linear (by intro a;dsimp [W,width];omega)
  have tm := ac.of_le (fun a => (show a.A.time≤a.A.cost by unfold Machine.cost;omega))
  have ss : Poly W (fun a => a.S) := linear (by intro a;dsimp [W,width];omega)
  have ll : Poly W (fun a => a.L) := linear (by intro a;dsimp [W,width];omega)
  have ip : Poly W (fun a => a.input.length) := linear (by intro a;dsimp [W,width];omega)
  have ini : Poly W (fun a => a.init.length) := linear (by intro a;dsimp [W,width];omega)
  have aux : Poly W (fun a => ∑ j,(a.M j).cost) := linear (by intro a;dsimp [W,width];omega)
  let B := fun a : Args n k => a.A.time+a.S+a.L+1
  have b : Poly W B := ((tm.add ss).add ll).add (c 1)
  have hd : Poly W (fun a => (head (B a)).cost) := by
    exact ((c KM).mul (((c 1000).mul (b.add (c 1))).pow 2)).of_le (fun a => by
      apply (cost_parseM_le _ (show (request (B a)).LoopFree from ⟨lf_frmL ..,lf_frmL ..⟩) _ _).trans
      apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
      simp [request,pcount,pcount_frmL];omega)
  have tl : Poly W (fun a => (tail (B a)).cost) :=
    ((c KM).mul (((((c 4).mul b).add (c 2)).add (c 2)).pow 2)).of_le (fun a => cost_idM_le _)
  have nn := ((c (CSM.nn (carrier 0))).add ((c 4096).mul b)).of_le (fun a => (width_eq (B a)).le)
  have y : Poly W (fun a => scale a.M a.A.time a.S a.L) := by
    have f := ((((c 2).add tm).add ll).add b).add ((c 4).mul nn)
    exact (((f.add (c 4)).add hd).add tl).add aux
  let C := fun a : Args n k => 3^45+(n+1)*1000000+a.init.length
  have coef : Poly W C := (c (3^45+(n+1)*1000000)).add ini
  have fact : Poly W (fun a => HashSignS.factK n k (C a)) := by
    unfold HashSignS.factK
    with_reducible repeat' first | exact coef | apply c | apply Poly.add | apply Poly.mul
  have two := ip.add (c 2)
  have ffix : Poly W (fun a => fixFactor a.input.length) := two.mul
    ((two.of_le (fun _ => GGMRoutine.size_le_self'' _)).add (c 1))
  exact (fact.mul (((c (n+1)).mul y).pow 20)).mul (ffix.mul ac)

set_option maxHeartbeats 900000 in
theorem uniform (n k : ℕ) : ∃ C d : ℕ,∀ a : Args n k,
    (SigncryptionAEPorts.machine a.route a.M a.S a.L a.A a.input a.init).cost≤C*(width a+1)^d := by
  obtain ⟨C,d,cost⟩ := polynomial n k
  exact ⟨C,d,fun a => (bound a.route a.M a.S a.L a.A a.input a.init).trans (cost a)⟩
end Foundations.SigncryptionAEPortCost
