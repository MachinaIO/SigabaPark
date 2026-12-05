import Definitions.Def_Foundations_CramerShoup_RedInitBudget
import Definitions.Def_Foundations_CramerShoup_RedWitnessDriver

/-! # A joint cost certificate for a finite table of local and external channels -/
namespace Foundations.CSM.ChannelBudget
open SigabaNeo Cslib MRoutine

structure Family where
  make : CramerShoup.Comp → ℕ → Machine
  bounded : Bounded make

structure Cap where
  get : CramerShoup.Comp → ℕ
  bound : ∀ C, get C ≤ nn C

inductive Phase (ops : ℕ)
  | local (m : Family) (cap : Cap) (init : Bool)
  | exchange (op : Fin ops) (m n : Family) (cap : Cap) (lim : CramerShoup.Comp → ℕ) (init : Bool)

def components {ops : ℕ} : Phase ops → List Family
  | .local m .. => [m]
  | .exchange _ m n .. => [m,n]

variable {channels ops : ℕ} (ph : Fin channels → Phase ops)

def families := (List.ofFn ph).flatMap components
noncomputable def parts (C : CramerShoup.Comp) (t : ℕ) := (families ph).map fun f => f.make C t
noncomputable def tapes (C : CramerShoup.Comp) (t : ℕ) := ((parts ph C t).map Machine.tapes).foldr max 0
noncomputable def budget (C : CramerShoup.Comp) (t : ℕ) := 4*nn C+4+((parts ph C t).map Machine.cost).sum

private theorem sum_poly (fs : List Family) : ∃ K d : ℕ, ∀ C t, ((fs.map fun f => (f.make C t).cost).sum) ≤ K*X C t^d := by
  induction fs with
  | nil => exact ⟨0,0,fun _ _ => by simp⟩
  | cons f fs ih =>
    obtain ⟨a,b,ha⟩ := f.bounded
    obtain ⟨c,d,hc⟩ := ih
    refine ⟨a+c,max b d,fun C t => ?_⟩
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add ((ha C t).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (one_le_X C t) (le_max_left ..))))
      ((hc C t).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (one_le_X C t) (le_max_right ..))))

theorem uniform : ∃ K d : ℕ, ∀ C t, budget ph C t ≤ K*X C t^d := by
  obtain ⟨k,d,h⟩ := sum_poly (families ph)
  refine ⟨131076+k,max 1 d,fun C t => ?_⟩
  have hx := one_le_X C t
  have hn := nn_le C t
  have hh : X C t ≤ X C t^max 1 d := by simpa using (Nat.pow_le_pow_right hx (le_max_left 1 d))
  have hh' := (h C t).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (le_max_right 1 d)))
  unfold budget parts; rw [List.map_map,Nat.add_mul]
  exact Nat.add_le_add (by omega) hh'

private theorem tape_sum (ms : List Machine) :
    3^((ms.map Machine.tapes).foldr max 0) ≤ 1+(ms.map Machine.cost).sum := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons,List.foldr_cons,List.sum_cons]
    rcases le_total m.tapes ((ms.map Machine.tapes).foldr max 0) with h|h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; have := EtMR.pow_tapes_le m; omega

theorem padded (C : CramerShoup.Comp) (t : ℕ) : 3^tapes ph C t ≤ budget ph C t := by
  have := tape_sum (parts ph C t); unfold tapes budget; omega

theorem member (C : CramerShoup.Comp) (t : ℕ) (i : Fin channels) (f : Family) (hf : f ∈ components (ph i)) :
    (f.make C t).cost ≤ budget ph C t ∧ (f.make C t).tapes ≤ (HashSignS.padM (tapes ph C t)).tapes := by
  have hfm : f ∈ families ph := List.mem_flatMap.mpr ⟨ph i,List.mem_ofFn.mpr ⟨i,rfl⟩,hf⟩
  have hM : f.make C t ∈ parts ph C t := List.mem_map_of_mem hfm
  have hs := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := Machine.cost) hM)
  constructor
  · unfold budget; omega
  · change (f.make C t).tapes ≤ ((parts ph C t).map Machine.tapes).foldr max 0
    generalize hms : (parts ph C t).map Machine.tapes = ms
    have h : (f.make C t).tapes ∈ ms := hms ▸ List.mem_map_of_mem hM
    clear hms; induction ms with
    | nil => simp at h
    | cons a ms ih =>
      rcases List.mem_cons.mp h with he|he
      · simp [he]
      · exact (ih he).trans (le_max_right ..)

noncomputable def routine (C : CramerShoup.Comp) (t : ℕ) (i : Fin channels) :
    Relay.FwdRoutine (42+mTapes (HashSignS.padM (tapes ph C t))+3) ops :=
  match h : ph i with
  | .local m cap init => LocalRoutine.routine C ops _ (m.make C t)
      (member ph C t i m (by simp [h,components])).2 (cap.get C) (budget ph C t) init
  | .exchange o m n cap lim init => ExchangeRoutine.routine C o _ (m.make C t) (n.make C t)
      (member ph C t i m (by simp [h,components])).2 (member ph C t i n (by simp [h,components])).2
      (cap.get C) (lim C) (budget ph C t) init

theorem resources (C : CramerShoup.Comp) (t : ℕ) (i : Fin channels) :
    let R := routine ph C t i
    let Y := budget ph C t
    R.time ≤ 1000000*Y^2 ∧ Fintype.card R.State ≤ 1000000*Y^2 := by
  dsimp only
  have hn : nn C ≤ budget ph C t := by unfold budget; omega
  have hy : 1 ≤ budget ph C t := by unfold budget; omega
  unfold routine; split
  next m cap init h =>
    exact RedJointCost.local_bound C _ _ _ _ _ _ _ _ hy hn ((cap.bound C).trans hn) le_rfl
      (member ph C t i m (by simp [h,components])).1
  next o m n cap lim init h =>
    exact RedJointCost.exchange C _ _ _ _ _ _ _ _ _ _ _ hy hn ((cap.bound C).trans hn) le_rfl
      (member ph C t i m (by simp [h,components])).1 (member ph C t i n (by simp [h,components])).1

noncomputable def clock (C : CramerShoup.Comp) (t : ℕ) := 1000000*budget ph C t^2

theorem standard {ops : ℕ} (ph : Fin 4 → Phase ops) : ∃ K d : ℕ, ∀ C t N (A : Machine 2), N ≤ Nb C →
    (RedInline.machine C N A (routine ph C t) (clock ph C t) (nn C) []).cost ≤ K*X C t^d*A.cost := by
  obtain ⟨k,d,h⟩ := uniform ph
  refine ⟨RedJointCost.factor ops*k^20*1000000000000000,d*20+3,fun C t N A hN => ?_⟩
  have hb := RedJointCost.wrapper C (routine ph C t) (clock ph C t) (nn C) (budget ph C t) t N
    (by unfold budget; omega) (padded ph C t) (fun i => (resources ph C t i).2) le_rfl (by unfold budget; omega) hN A
  apply hb.trans
  calc
    _ ≤ RedJointCost.factor ops*(k*X C t^d)^20*(1000000000000000*X C t^3)*A.cost := by gcongr; apply h
    _ = _ := by rw [mul_pow,← pow_mul,pow_add]; ring

theorem witness (ph : Fin 6 → Phase 1) : ∃ K d : ℕ, ∀ C t (A : Machine 2),
    (InlineFwd.fwdMachine (routine ph C t) (WitnessDriver.driver C A) [] (clock ph C t) (nn C)).cost ≤ K*X C t^d*A.cost := by
  obtain ⟨k,d,h⟩ := uniform ph
  obtain ⟨k',d',hc⟩ := WitnessDriver.inlined_cost
  refine ⟨k'*k^20,d*20+d',fun C t A => ?_⟩
  have hb := hc C t (tapes ph C t) (clock ph C t) (nn C) (budget ph C t) A (routine ph C t) (by unfold budget; omega) (padded ph C t)
    (fun i => (resources ph C t i).2) le_rfl (by unfold budget; omega)
  apply hb.trans
  calc
    _ ≤ k'*(k*X C t^d)^20*X C t^d'*A.cost := by gcongr; apply h
    _ = _ := by rw [mul_pow,← pow_mul,pow_add]; ring

end Foundations.CSM.ChannelBudget
